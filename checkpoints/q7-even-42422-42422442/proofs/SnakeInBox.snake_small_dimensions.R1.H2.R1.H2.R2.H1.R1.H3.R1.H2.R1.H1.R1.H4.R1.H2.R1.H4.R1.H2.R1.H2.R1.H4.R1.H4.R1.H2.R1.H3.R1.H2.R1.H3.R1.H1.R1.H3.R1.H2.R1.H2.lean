import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s23046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999919636250640) (lf 57349) (lf 57349)) (node (lf 32438747488267) (lf 8265069170114444247064) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967755) (lf 1004399484933111844) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 882798990016872490) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1006739467) (lf 123158389325876) (lf 1006739467) (lf 1006739467)) (node (lf 8929061901273685835922) (lf 109955995041832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 9002803816279254106120) (lf 64327135043605) (lf 64327135043605)) (lf 2023543)) (node (node (lf 114910844559497) (lf 711647909451644944) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638710399027) (lf 1008919572671741998) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056415) (lf 1071934784022216718) (lf 2056415) (lf 2056415)) (lf 3219847)) (node (node (lf 10335977612) (lf 8265069165716397735952) (lf 10335977612) (lf 10335977612)) (node (lf 15503794375) (lf 7822320309438543102010) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 15972810812) (lf 16443580645) (lf 16443580645)) (lf 3457357))) (node (node (node (lf 1089541) (lf 107212987334686) (lf 1089541) (lf 1089541)) (node (lf 15906250893) (lf 927828389891735582) (lf 15906250893) (lf 15906250893)) (node (lf 53331750412361) (lf 127558314950716) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788341966) (lf 1098975073886765104) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13758472331) (lf 918841538850160698) (lf 13758472331) (lf 13758472331)) (node (lf 64325255864341) (lf 1080966172666970152) (lf 64325255864341) (lf 64325255864341)) (node (lf 581655) (lf 7674728314962298044424) (lf 581655) (lf 581655)) (lf 8121032761)) (node (node (lf 14295441557) (lf 1008885487810969616) (lf 14295441557) (lf 14295441557)) (node (lf 34638576148527) (lf 1080963973643681844) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 738671706776043540) (lf 15101305045) (lf 15101305045)) (lf 3473689)) (node (node (lf 999886538786652302) (lf 6862900447727854010392) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912455614601) (lf 7600977402648716738632) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 7674638258362913259556) (lf 15638257863) (lf 15638257863)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 13086654504) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060943) (lf 8855256897381701435422) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858317001) (lf 7231763262812585050120) (lf 114912858317001) (lf 114912858317001)) (node (lf 7583965233) (lf 1071957873766400056) (lf 7583965233) (lf 7583965233))) (node (node (lf 113810124972175) (lf 954875284275494988) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107957927) (lf 1117015860944044072) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 936825693676208140) (lf 6510288981) (lf 6510288981)) (lf 17114816755)) (node (node (lf 6715326495144419672198) (lf 900799095143563280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911309471) (lf 1008919572671742004) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976714764496) (lf 101166076067876) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227943)) (node (node (lf 30239724199943) (lf 1008889885857529880) (lf 30239724199943) (lf 30239724199943)) (node (lf 8560262142083443753096) (lf 9150593979034708475980) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 1062939679261163556) (lf 132506789404873) (lf 132506789404873)) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 139651063988264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688721) (lf 9150666011339979096094) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353737) (lf 6494001586253917896712) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 1071971067906097212) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 1144037463741677664) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772813353) (lf 1080963973643681838) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885001) (lf 114358739402766) (lf 16711885001) (lf 16711885001)) (lf 1148555360443678942)) (node (node (lf 972861642219094152) (lf 8264979093723850162192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 8265042165009354391606) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 127555160834096) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 31338833174537) (lf 7379535382582227583000) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323589) (lf 9150666047623862812768) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 8707691956389057855526) (lf 16846266603) (lf 16846266603)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 107212584632344) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 9371900836136794882072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 1004399485067329574) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567834670) (lf 1071950177185005610) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11476770955) (lf 139651063988276) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 123151745187880) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726246480931749908) (lf 7674674271766769500168) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114800375)) (node (node (lf 936845489248239752) (lf 8264852992934283558928) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 94905178124558541550665754) (lf 1080980466318344238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 9002866869972572291086) (lf 1728667) (lf 1728667)) (lf 3547567)) (node (node (lf 120956615032972) (lf 8265096187314162008080) (lf 120956615032972) (lf 120956615032972)) (node (lf 8486430125394151096454) (lf 8855355991966666555450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 134153170223166) (lf 15906676933) (lf 15906676933)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 900827138461597726) (lf 4630585349) (lf 4630585349)) (node (lf 129754184630412) (lf 1144001175226744862) (lf 129754184630412) (lf 129754184630412)) (node (lf 62127843434513) (lf 630578718649188360) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211053) (lf 8781478939281100046386) (lf 7584211053) (lf 7584211053))) (node (node (lf 13758505101) (lf 1008913531397734458) (lf 13758505101) (lf 13758505101)) (node (lf 64324987297813) (lf 1080973869248479272) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 8707800026287440527368) (lf 1777863) (lf 1777863)) (lf 136905641238713)) (node (node (lf 2080579607) (lf 79168327237648) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705583) (lf 1008908577555300404) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810645) (lf 765693304540315668) (lf 1810645) (lf 1810645)) (lf 3408159)) (node (node (lf 8191210140077751713934) (lf 9371657641756916432920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455598217) (lf 9371900862525073948744) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 801730897652367396) (lf 15503777959) (lf 15503777959)) (lf 3375457))) (node (node (node (lf 1006706695) (lf 107214866432040) (lf 1006706695) (lf 1006706695)) (node (lf 34637770743823) (lf 8855274911780210950174) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573321) (lf 7674512142180183867400) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074449) (lf 9003074058645175894072) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600770206283894702214) (lf 1144026468625399884) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135802102669479) (lf 1144050653250650152) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 1098955282677465100) (lf 6510288969) (lf 6510288969)) (lf 16846250171)) (node (node (lf 10330573011789929414664) (lf 1008885487811067920) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019321196298398) (lf 1144030862041055284) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123709958062288) (lf 96768163708966) (lf 123709958062288) (lf 123709958062288)) (lf 3162411)) (node (node (lf 100066766635142) (lf 819738698689445912) (lf 100066766635142) (lf 100066766635142)) (node (lf 15772278987) (lf 9372062994310682837068) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 765703200144965670) (lf 136904835899593) (lf 136904835899593)) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 107214866432046) (lf 40134926016521) (lf 40134926016521)) (node (lf 1369155862660448272) (lf 100059182383144) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8855446076609906966728) (lf 7674593206973476683784) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121131093) (lf 1099005860212703292) (lf 8121131093) (lf 8121131093))) (node (node (lf 10035244958226898321416) (lf 5829855753602429288464) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 66524279136297) (lf 1008908577555300398) (lf 66524279136297) (lf 66524279136297)) (node (lf 761883) (lf 747675607495917582) (lf 761883) (lf 761883)) (lf 9408965512754617893054)) (node (node (lf 972878684850651272) (lf 7527172381168909221904) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681115943859833552900) (lf 8855355989767643299894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 11945869362) (lf 1990851) (lf 1990851)) (lf 3391803)) (node (node (lf 26940786647049) (lf 8264979098121896673304) (lf 26940786647049) (lf 26940786647049)) (node (lf 8117504253868195217548) (lf 1004392885984198664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 936839987327369254) (lf 16040943787) (lf 16040943787)) (lf 107212047712272)))) (node (node (node (node (lf 1335431) (lf 900827138058944536) (lf 1335431) (lf 1335431)) (node (lf 11879669925) (lf 9150666008041444212760) (lf 11879669925) (lf 11879669925)) (node (lf 8781650092566125297806) (lf 116010288382000) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735787) (lf 828759092486406192) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624270987) (lf 927848737836482614) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 837769590141796392) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 855758700152324104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880247)) (node (node (lf 12013707411) (lf 79167924535312) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 1117015860944044078) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956932425629850) (lf 8781695092272004923406) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326221)) (node (node (lf 10551960965571011592206) (lf 8855446040869469945872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259970569) (lf 8855392020763685584954) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 6494001601647080685604) (lf 15369543845) (lf 15369543845)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 1008913529518686238) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994347) (lf 900806791724957726) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192781) (lf 6051171642093026263048) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1062947375842558002) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 25840603766799) (lf 918844288233209928) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796967) (lf 1144026463994478632) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 639588116927201292) (lf 1728663) (lf 1728663)) (lf 1121531563521933496)) (node (node (lf 10671562903) (lf 918813493921431568) (lf 10671562903) (lf 10671562903)) (node (lf 69823216672799) (lf 1080973869248479284) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 828743699323617300) (lf 1040479) (lf 1040479)) (lf 3522847)) (node (node (lf 1351843) (lf 837753097467265048) (lf 1351843) (lf 1351843)) (node (lf 119311039013001) (lf 9372062992111659581512) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642281) (lf 7674674287159932289060) (lf 66528037642281) (lf 66528037642281)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 116561319460904) (lf 10134560903) (lf 10134560903)) (node (lf 61027123585063) (lf 7822338308443889827870) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085573265) (lf 9127297032) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856689) (lf 1071961172301299772) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 927828394254614662) (lf 1144027568137027662) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135801968418983) (lf 113254932578350) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901657) (lf 91268994875406) (lf 8120901657) (lf 8120901657)) (lf 892989)) (node (node (lf 10330573028832560971784) (lf 6863008529720864587792) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1556664) (lf 1117024657037197364) (lf 1556664) (lf 1556664)) (node (lf 1892581) (lf 129753513033766) (lf 1892581) (lf 1892581)) (lf 3178801)) (node (node (lf 1035927981061849222) (lf 1080947480969248792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 9371954909019137376334) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 8560081975002093977638) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 123156241842222) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174686353) (lf 113254932529192) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906933904) (lf 6789167505832317108232) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 136905641320661) (lf 9003074061943710777406) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 79724190736521) (lf 7379382255796850196496) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279119897) (lf 1008916274136809518) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007643) (lf 9002803819577788989454) (lf 1007643) (lf 1007643)) (lf 8523817073)) (node (node (lf 1269907) (lf 9150485859658302554128) (lf 1269907) (lf 1269907)) (node (lf 117111747289221) (lf 8855392018564662329398) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 12348522552) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 57727112224777) (lf 8265042148516679974936) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898083468) (lf 1044957718224109576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429734148749317144652) (lf 1098969576328626214) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 878301992559493136)))) (node (node (node (node (lf 1597579) (lf 1080971123154092056) (lf 1597579) (lf 1597579)) (node (lf 15906201765) (lf 86864908582942) (lf 15906201765) (lf 15906201765)) (node (lf 44535523156041) (lf 1099000916437008432) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 936845484885508144) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1207006482449645572) (lf 1116999922186387510) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 33538930286613) (lf 1144014369366392872) (lf 33538930286613) (lf 33538930286613)) (node (lf 974937) (lf 1062924286098374664) (lf 974937) (lf 974937)) (lf 9372063017957968363702)) (node (node (lf 46732801155093) (lf 900799095143464976) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126002723126591642) (lf 1144050653250650158) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794717) (lf 9932603412) (lf 794717) (lf 794717)) (lf 3522833)) (node (node (lf 86441664369572064459407374) (lf 9372026932528314974224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877768) (lf 9371954898024021098554) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 8560036937906308562980) (lf 7047274535) (lf 7047274535)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 13086605352) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 1116979577059967006) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750363153) (lf 6567680476157833232392) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194641) (lf 882806686598266936) (lf 7584194641) (lf 7584194641))) (node (node (lf 87420906365067) (lf 1117002671837872200) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855654) (lf 1080980466318344232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630359) (lf 747674507984289804) (lf 1630359) (lf 1630359)) (lf 1121530463204868280)) (node (node (lf 12282159251) (lf 1116971880478523408) (lf 12282159251) (lf 12282159251)) (node (lf 17114325179) (lf 1008918473160097844) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 1062930883168141332) (lf 2089183) (lf 2089183)) (lf 3309861)) (node (node (lf 1351717) (lf 1143997876691861528) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 8855392030659290234956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 855774093315112996) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 131954482479144) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 9371900839435329765406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724066449) (lf 6493992579054663139336) (lf 114912724066449) (lf 114912724066449)) (node (lf 1085498367919390896) (lf 1071964470836232252) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 44531361898509) (lf 1144030866671910996) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 139646432870446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 101164599672846) (lf 14564368537) (lf 14564368537)) (lf 8523735103)) (node (node (lf 101715094446217) (lf 9371765723749927010320) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 8264979114614571089974) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 104465013653546) (lf 1876131) (lf 1876131)) (lf 3391797)) (node (node (lf 57727112241189) (lf 8264961083723387158552) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 9371954912317672259668) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 8781451911086266007590) (lf 1925227) (lf 1925227)) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 139651063988270) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837769598262853778) (lf 136347495284776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 792708305234821128) (lf 1728707) (lf 1728707)) (lf 136355885498580)) (node (node (lf 114910844559503) (lf 8855121781696298680336) (lf 114910844559503) (lf 114910844559503)) (node (lf 136901614297241) (lf 1008918473160097838) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810635) (lf 882783596854083598) (lf 1810635) (lf 1810635)) (lf 991329)) (node (node (lf 10671579275) (lf 8855355968876922372112) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172895966150788) (lf 9371954895824997842998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 13153894460) (lf 7315693605) (lf 7315693605)) (lf 3408201)) (node (node (lf 57728185999369) (lf 8265060162915189489688) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 14161362986) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676941) (lf 792726996932493354) (lf 15906676941) (lf 15906676941)) (lf 954852740864573456))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144021517400522768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 8265096191712208519192) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405666967751) (lf 116009483075620) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 936842186350624810) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2885787659) (lf 131954482479156) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286643) (lf 112155286732840) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632900) (lf 6789203534629336137736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147447)) (node (node (lf 792713258540826760) (lf 6862900443329807499280) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 34638710399019) (lf 1117005965339246638) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826971) (lf 1098956382189092878) (lf 1826971) (lf 1826971)) (lf 3252619)) (node (node (lf 120956615032972) (lf 8855364976076177129488) (lf 120956615032972) (lf 120956615032972)) (node (lf 13490512007) (lf 8265042167208377647162) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 16375513148) (lf 15638241477) (lf 15638241477)) (lf 3359055))) (node (node (node (lf 872488965) (lf 819744752982736926) (lf 872488965) (lf 872488965)) (node (lf 15906152589) (lf 1008893184392364062) (lf 15906152589) (lf 15906152589)) (node (lf 62127843434569) (lf 129756532932668) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696983758) (lf 8560226095687728234544) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9731940485) (lf 927848738104918074) (lf 9731940485) (lf 9731940485)) (node (lf 33538661720085) (lf 1116994970222805032) (lf 33538661720085) (lf 33538661720085)) (node (lf 974871) (lf 8560172030501967134728) (lf 974871) (lf 974871)) (lf 136905775554745)) (node (node (lf 14295408773) (lf 1080943082922639376) (lf 14295408773) (lf 14295408773)) (node (lf 34638576148511) (lf 1116992771199516724) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 9002749779680795328532) (lf 15101305037) (lf 15101305037)) (lf 3490073)) (node (node (lf 999903581552459926) (lf 8264852997332330070040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128106595147913) (lf 7822338331533634011208) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 8560081973902582349860) (lf 15638257831) (lf 15638257831)) (lf 3391835))) (node (node (node (lf 11074183301) (lf 100066497314856) (lf 11074183301) (lf 11074183301)) (node (lf 34637770743847) (lf 9371765731446508404766) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573325) (lf 7674485120582419595272) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107241) (lf 1098979471933276216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113810124955787) (lf 1008918479804039244) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717107957911) (lf 1144037459110920232) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 1044912086343712780) (lf 5973385289) (lf 5973385289)) (lf 17114816747)) (node (node (lf 1253401) (lf 918813493921480720) (lf 1253401) (lf 1253401)) (node (lf 140200551866551) (lf 1144027563506122804) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976714764496) (lf 11006345252) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326247)) (node (node (lf 56628540203047) (lf 1080947480969199640) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 9371954907919625748556) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 1071946878650122276) (lf 136904835915977) (lf 136904835915977)) (lf 3244397))) (node (node (node (lf 1122313) (lf 10939170862) (lf 1122313) (lf 1122313)) (node (lf 1369155862660497448) (lf 9372026940224896368670) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123709085524113) (lf 6789149491433807593480) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880243) (lf 1098992666072973372) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 1117024662070427760) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813337) (lf 1116992771199516718) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564270233) (lf 130851414065166) (lf 14564270233) (lf 14564270233)) (lf 1148555360443547838)) (node (node (lf 972878684850667668) (lf 8855274904083629555728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 46734412161093) (lf 8855337975369133785142) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 130853695766576) (lf 1990891) (lf 1990891)) (lf 3473719)) (node (node (lf 57728185999399) (lf 7527109335172172431384) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724033677) (lf 9372026976508780085344) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 9002839861568947552294) (lf 15906726059) (lf 15906726059)) (lf 878285499884830736)))) (node (node (node (node (lf 1597573) (lf 107212584681496) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 8855446045267516456984) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 116009617293350) (lf 131405532684431) (lf 131405532684431)) (node (lf 110620845065368920025317422) (lf 1098971775351881770) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624254603) (lf 878304194132918326) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 131948911951912) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470204565) (lf 8707691939896383438856) (lf 134704470204565) (lf 134704470204565)) (lf 16712130791)) (node (node (lf 1204243) (lf 8855148803294062952464) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 1117009263874179118) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 7674728318260832927758) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 14765162636) (lf 8855391997673941401616) (lf 14765162636) (lf 14765162636)) (node (lf 1646665) (lf 9150503897146556252218) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 114362363281476) (lf 15906676901) (lf 15906676901)) (lf 3539279))) (node (node (node (lf 2483134469) (lf 918841536971112478) (lf 2483134469) (lf 2483134469)) (node (lf 129753781928076) (lf 86864908632094) (lf 129753781928076) (lf 129753781928076)) (node (lf 53331750395977) (lf 7674476113383164837896) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 9002839868166017318962) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155205) (lf 1080971125435793466) (lf 1155205) (lf 1155205)) (node (lf 93089501971846011145191444) (lf 1144024264971190312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2023641) (lf 8781587002582412951560) (lf 2023641) (lf 2023641)) (lf 136905641107641)) (node (node (lf 3691192343) (lf 819734300642885648) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705567) (lf 1080966172666970164) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810637) (lf 792714902304587796) (lf 1810637) (lf 1810637)) (lf 3440927)) (node (node (lf 303139) (lf 83565971046424) (lf 303139) (lf 303139)) (node (lf 128107668906181) (lf 8855446071655795523656) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 8781451909986754379812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225))) (node (node (node (lf 2617319431) (lf 109964249595944) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585067) (lf 9150422816960100646942) (lf 61027123585067) (lf 61027123585067)) (node (lf 132505178595529) (lf 90169080578056) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074417) (lf 936853181466918972) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 927820697673220230) (lf 954876383787122766) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841255) (lf 100059182432302) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 81373390077966) (lf 6510288921) (lf 6510288921)) (lf 1144052310303654074)) (node (node (lf 10330573028832560988180) (lf 1080943082922737680) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819308721) (lf 1080987063388209204) (lf 12819308721) (lf 12819308721)) (node (lf 843877) (lf 101166210285606) (lf 843877) (lf 843877)) (lf 3195179)) (node (node (lf 126456052375714) (lf 837753097467363352) (lf 126456052375714) (lf 126456052375714)) (node (lf 13893197963) (lf 8265096221399022469198) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 6567833615037838524454) (lf 136905372803273) (lf 136905372803273)) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 109964249595950) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450129) (lf 102258474074152) (lf 1450129) (lf 1450129)) (node (lf 8265082710607389065360) (lf 8560036922513145774088) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121131061) (lf 1071986461069115452) (lf 8121131061) (lf 8121131061))) (node (node (lf 10035389073414974177288) (lf 684626311284719632) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136281) (lf 1080966172666970158) (lf 66524279136281) (lf 66524279136281)) (node (lf 680011) (lf 7010510423617259749390) (lf 680011) (lf 680011)) (lf 1040505)) (node (node (lf 1269787) (lf 7600959357463881646096) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 9371864823832450269238) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 104465550524466) (lf 1990819) (lf 1990819)) (lf 3178813)) (node (node (lf 57727649128485) (lf 8855274908481676066840) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707800064226900869260) (lf 1004399483054063624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846250155) (lf 1044926379994873894) (lf 16846250155) (lf 16846250155)) (lf 107212047761424)))) (node (node (node (node (lf 1597575) (lf 927848735823216664) (lf 1597575) (lf 1597575)) (node (lf 11879669901) (lf 9372026936926361485336) (lf 11879669901) (lf 11879669901)) (node (lf 8781650092566125265038) (lf 122607358148656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 7674674293757002055728) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 1008913531129298998) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 1008906378532012072) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 882780298319200264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783975)) (node (node (lf 12013723795) (lf 79168327188496) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 1144037459110920238) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 90169885884436) (lf 1810525) (lf 1810525)) (lf 3375377)) (node (node (lf 10551960982613777399830) (lf 9150593946049359642640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874249) (lf 9150539925943575281722) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 747687702123823140) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473749))) (node (node (node (lf 4630814725) (lf 1080971123556745246) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 918821190502875166) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395921) (lf 6124958618387998687240) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211025) (lf 1071954575231516722) (lf 7584211025) (lf 7584211025))) (node (node (lf 43432789811215) (lf 927851487487967304) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638441930775) (lf 1008919572671741992) (lf 34638441930775) (lf 34638441930775)) (node (lf 2023647) (lf 9395732492) (lf 2023647) (lf 2023647)) (lf 1121531563521802424)) (node (node (lf 10268893319) (lf 954842291477266448) (lf 10268893319) (lf 10268893319)) (node (lf 69823216607263) (lf 1117002666804314164) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 9002839851673342902292) (lf 778271) (lf 778271)) (lf 3178789)) (node (node (lf 1368227) (lf 1008889885857480728) (lf 1368227) (lf 1368227)) (node (lf 128107132035209) (lf 7822347340931912024140) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 8707691955289546227748) (lf 62129453998121) (lf 62129453998121)) (lf 3539297))) (node (node (node (lf 11208302727) (lf 123156241842216) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 9371864810638310735902) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178595473) (lf 114358336749576) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057660081) (lf 936856480001851452) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187857) (lf 1008922877850550356) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 123151745187886) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 93468018163726) (lf 15101272277) (lf 15101272277)) (lf 761917)) (node (node (lf 84122774184073) (lf 7822239221555506102288) (lf 84122774184073) (lf 84122774184073)) (node (lf 1556656) (lf 1144046255204073524) (lf 1556656) (lf 1556656)) (node (lf 1925349) (lf 130853024677926) (lf 1925349) (lf 1925349)) (lf 3211569)) (node (node (lf 26940786663461) (lf 1116976278525083672) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 9372062995410194464846) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425608) (lf 9002803832771928522790) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 123158389325870) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 116553870065704) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 765686707470549000) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 136905641205973) (lf 8707908145663846449220) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697059469) (lf 7526956208386795044880) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279021593) (lf 1117002666804314158) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608356753915930) (lf 828740400788733966) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523817057)) (node (node (lf 1269899) (lf 9371846788543219826704) (lf 1269899) (lf 1269899)) (node (lf 7822338331541218279556) (lf 9371900852629469298742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 127555697705016) (lf 7315726437) (lf 7315726437)) (lf 3293509)) (node (node (lf 31339370061833) (lf 8855337958876459368472) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 14966439950) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 8781505954281794551846) (lf 16175177963) (lf 16175177963)) (lf 837759150552727568)))) (node (node (node (node (lf 1335443) (lf 1116999920173121560) (lf 1335443) (lf 1335443)) (node (lf 15906201741) (lf 819741997224230942) (lf 15906201741) (lf 15906201741)) (node (lf 53331750412365) (lf 116010825252920) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 1044931877553012784) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1207006482650996740) (lf 1144021519950659638) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 64325524332597) (lf 900822184887795752) (lf 64325524332597) (lf 64325524332597)) (node (lf 729111) (lf 1071931485487333384) (lf 729111) (lf 729111)) (lf 2039929)) (node (node (lf 10268876947) (lf 918813493921382416) (lf 10268876947) (lf 10268876947)) (node (lf 4094124085) (lf 837769590141796404) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 134150351650836) (lf 6241820749) (lf 6241820749)) (lf 3375385)) (node (node (lf 87421577519247) (lf 9372062961325334003728) (lf 87421577519247) (lf 87421577519247)) (node (lf 99135754527527676485861384) (lf 9150666026733141884986) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 9002758795676143108132) (lf 7449927719) (lf 7449927719)) (lf 3408215))) (node (node (node (lf 13221568645) (lf 3489988643) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 1144001175226843166) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843385361) (lf 6789041405042750504968) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194609) (lf 936849882932019256) (lf 7584194609) (lf 7584194609))) (node (node (lf 113809185431691) (lf 1144024269602144328) (lf 113809185431691) (lf 113809185431691)) (node (lf 93696104730989123407855638) (lf 1117009263874179112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 792710504258076684) (lf 2023575) (lf 2023575)) (lf 1040507)) (node (node (lf 10671546503) (lf 1143993478645399568) (lf 10671546503) (lf 10671546503)) (node (lf 12819292319) (lf 1080976068271767604) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 1098959680723976212) (lf 1826975) (lf 1826975)) (lf 3326245)) (node (node (lf 10773348921001831055364) (lf 83566373748760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560226109437932765320) (lf 9150539935839179931724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487591464) (lf 882795691481989156) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3228009))) (node (node (node (lf 13355835527) (lf 136350381572136) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 8855446048566051340318) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 738665109706276872) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 1098986069003108412) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 26939175854089) (lf 1080987068958376032) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076626847213796245654) (lf 837769590141796398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 9529950222) (lf 15101272265) (lf 15101272265)) (lf 115457101795695841518534718)) (node (node (lf 119309428007061) (lf 7379535378184181071888) (lf 119309428007061) (lf 119309428007061)) (node (lf 1614019) (lf 8855274924974350483510) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 129753781469226) (lf 1925351) (lf 1925351)) (lf 3506485)) (node (node (lf 31339370061863) (lf 8855256894083166552088) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114947084) (lf 9150666041026793046100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 9002812839971183280166) (lf 7449976939) (lf 7449976939)) (lf 3441023))) (node (node (node (lf 900803497552822404) (lf 113262784528436) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1089973376620322978) (lf 139646432821288) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990867) (lf 7010555456314998652936) (lf 1990867) (lf 1990867)) (lf 1117027414004498644)) (node (node (lf 97316510998665) (lf 9150269686876188377104) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 1080976068271767598) (lf 16711622809) (lf 16711622809)) (node (lf 2056413) (lf 936826793187835918) (lf 2056413) (lf 2056413)) (lf 925793)) (node (node (lf 12550660251) (lf 9150503874056812068880) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 13959299132) (lf 7852564517) (lf 7852564517)) (lf 3424585)) (node (node (lf 89462576903014139050622984) (lf 8855355973274968883224) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100949364644900102929465358) (lf 1728572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152652) (lf 8707664936990316838954) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 954870333050617872))))) (node (node (node (node (node (lf 1106053) (lf 878288798956634136) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 8855392002071987912728) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912858267791) (lf 122606552842276) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438094895) (lf 1044928579018129450) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9597722763) (lf 136352529055796) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 113254932578344) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 7674647250169005228040) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523800631)) (node (node (lf 7674638247921714299016) (lf 7526983229984559317008) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 33539064487979) (lf 1144027563506122798) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 7674701296663068655630) (lf 1728715) (lf 1728715)) (lf 3293443)) (node (node (lf 14765211796) (lf 9150512881256066826256) (lf 14765211796) (lf 14765211796)) (node (lf 15503843527) (lf 7822338323837052616762) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 129755123646526) (lf 15638241445) (lf 15638241445)) (lf 3408207))) (node (node (node (lf 1409359877) (lf 878301993499017246) (lf 1409359877) (lf 1409359877)) (node (lf 96768433094796) (lf 1080950779504033822) (lf 96768433094796) (lf 96768433094796)) (node (lf 44535523123217) (lf 129757338239036) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974385) (lf 9003074054247129382960) (lf 1974385) (lf 1974385))) (node (node (lf 1187981) (lf 954870335869190202) (lf 1187981) (lf 1187981)) (node (lf 64325524299813) (lf 1144016568389681192) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038938879508502) (lf 9002893888271801679880) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905775456441)) (node (node (lf 954846693886673028) (lf 1116971880478474256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 1144014369366392884) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 6494001592850987663380) (lf 1843421) (lf 1843421)) (lf 3522841)) (node (node (lf 999903581552459918) (lf 8855148807692109463576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 119311039013061) (lf 8855355999663247949896) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 9002803831672416895012) (lf 16040911015) (lf 16040911015)) (lf 3539291))) (node (node (node (lf 13221666949) (lf 107214597963816) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 7527109338470707314718) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595533) (lf 8781289765007005958152) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 8707908139066776682552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113810124955783) (lf 1080976073842098252) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015777091751) (lf 1117024657037197352) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 1062926485121630220) (lf 8120901717) (lf 8120901717)) (lf 17114816699)) (node (node (lf 31337759285257) (lf 927820693310439440) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551866527) (lf 1008922871206674484) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709958095064) (lf 127554355527716) (lf 123709958095064) (lf 123709958095064)) (lf 3424553)) (node (node (lf 88859811120685952419553314) (lf 1116976278525034520) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13893214411) (lf 9150666036628746534988) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 1098968476816998436) (lf 136905372803301) (lf 136905372803301)) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 13086654510) (lf 22541666230281) (lf 22541666230281)) (node (lf 11216124826914795094032) (lf 9372062969021915398174) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178546321) (lf 747672308961034248) (lf 132505178546321) (lf 132505178546321)) (node (lf 16846315699) (lf 1062977062656868412) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398541) (lf 1144046259834699888) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524279136309) (lf 1144014369366392878) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711884953) (lf 134149948997646) (lf 16711884953) (lf 16711884953)) (lf 1148555359906676926)) (node (node (lf 7969822186296669536392) (lf 9150422809263519252496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681079912863791333380) (lf 9150485880549023481910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 134152230699056) (lf 1925315) (lf 1925315)) (lf 3506487)) (node (node (lf 57727112241161) (lf 7600896311467144855576) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960662733) (lf 9372063005305799114848) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846282987) (lf 855775192826740774) (lf 16846282987) (lf 16846282987)) (lf 878288798419763216)))) (node (node (node (node (lf 1138823) (lf 878301993096364056) (lf 1138823) (lf 1138823)) (node (lf 15772115115) (lf 9150593950447406153752) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 122606687060006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332567638062) (lf 8707718980185845383210) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403045515) (lf 900827140072210486) (lf 10403045515) (lf 10403045515)) (node (lf 33538661834773) (lf 136347495333928) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406084) (lf 8781478916191355863048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130743)) (node (node (lf 10134659219) (lf 9150296708473952649232) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 1144030862041055278) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 8781532962685419290638) (lf 1663131) (lf 1663131)) (lf 3178765)) (node (node (lf 1302559) (lf 9150539902853831098384) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 9371864826031473524794) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 130855843250256) (lf 16443547845) (lf 16443547845)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 927848736225869854) (lf 4630618117) (lf 4630618117)) (node (lf 129754184581260) (lf 1008893184392413214) (lf 129754184581260) (lf 129754184581260)) (node (lf 62127843418185) (lf 5460875831733246869512) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 855781789896507442) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1679501) (lf 1116999922454822970) (lf 1679501) (lf 1679501)) (node (lf 93091568025198314593337364) (lf 1008918473160097832) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777815) (lf 9002947931467330224136) (lf 1777815) (lf 1777815)) (lf 136904835801273)) (node (node (lf 3691241495) (lf 837748699420803088) (lf 3691241495) (lf 3691241495)) (node (lf 34638307647519) (lf 1116994970222805044) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 801722101559345172) (lf 794719) (lf 794719)) (lf 3473695)) (node (node (lf 319523) (lf 83566373699608) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 9150593976835685220424) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 9002812838871671652388) (lf 1908841) (lf 1908841)) (lf 3440993))) (node (node (node (lf 2617368583) (lf 112163272884264) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810447) (lf 9371783745845017919518) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858284177) (lf 96766150443016) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507191877809) (lf 1044939574134423612) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927828394321764490) (lf 1008919579315667022) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642841239) (lf 109955995041838) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 666610814203101198) (lf 8120901705) (lf 8120901705)) (lf 958573)) (node (node (lf 84628054252196339615170568) (lf 1116971880478572560) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12752191664) (lf 1117015860944044084) (lf 12752191664) (lf 12752191664)) (node (lf 876647) (lf 11140562982) (lf 876647) (lf 876647)) (lf 3457327)) (node (node (lf 126455045701766) (lf 900803493190074392) (lf 126455045701766) (lf 126455045701766)) (node (lf 8634004080183119200394) (lf 9371900865823608832078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 792724797909237798) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 112163272884270) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1974449) (lf 109955994992680) (lf 1974449) (lf 1974449)) (node (lf 8855378520966094717072) (lf 8707610875103090622472) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528305913909) (lf 1099008059235991612) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035389090457605750796) (lf 684626311687372816) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638497305) (lf 1116994970222805038) (lf 31339638497305) (lf 31339638497305)) (node (lf 679963) (lf 765690006005432334) (lf 679963) (lf 679963)) (lf 1040497)) (node (node (lf 3959676955) (lf 7822320286348798918672) (lf 3959676955) (lf 3959676955)) (node (lf 125908377215173) (lf 8855364996966898057270) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 129754318340146) (lf 1597603) (lf 1597603)) (lf 3350935)) (node (node (lf 31338833158153) (lf 9150422813661565763608) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132620) (lf 116007604027400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 1062940778772791334) (lf 15772246187) (lf 15772246187)) (lf 89619861766160)))) (node (node (node (node (lf 1204363) (lf 954870333587488792) (lf 1204363) (lf 1204363)) (node (lf 15906250923) (lf 9372062965723380514840) (lf 15906250923) (lf 15906250923)) (node (lf 8781650092016033906830) (lf 1044957720908464176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 855780690384879664) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 1080963977066709046) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 1080963973643681832) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 936823494652952584) (lf 729171) (lf 729171)) (lf 17114783927)) (node (node (lf 7748434236364146507923) (lf 819734300642836496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 1117024657037197358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 97866467393556) (lf 6510321749) (lf 6510321749)) (lf 3440913)) (node (node (lf 10551960982613777399822) (lf 9371954874934276915216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135754527527676485877828) (lf 8855446063959214129210) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 7231871364596804927524) (lf 1892455) (lf 1892455)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 1116999920575774750) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060971) (lf 1008893184392462366) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843418129) (lf 6272532570977943535624) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210993) (lf 1098976173398392882) (lf 7584210993) (lf 7584210993))) (node (node (lf 43433863553039) (lf 1008916280780783688) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307680295) (lf 1144027563506122792) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 6125057699778824273932) (lf 1826967) (lf 1826967)) (lf 9187586568371679461560)) (node (node (lf 12282175639) (lf 1008885487811018768) (lf 12282175639) (lf 12282175639)) (node (lf 12819325111) (lf 1144024264971190324) (lf 12819325111) (lf 12819325111)) (node (lf 1843423) (lf 882786895388966932) (lf 1843423) (lf 1843423)) (lf 3195173)) (node (node (lf 1400995) (lf 1080947480969150488) (lf 1400995) (lf 1400995)) (node (lf 128107668906121) (lf 8855365009061525962828) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 8781478931584518651940) (lf 66527500509225) (lf 66527500509225)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 123158389325864) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585039) (lf 9371873817837565493278) (lf 61027123585039) (lf 61027123585039)) (node (lf 123709085556937) (lf 127552476479496) (lf 123709085556937) (lf 123709085556937)) (node (lf 132506789224625) (lf 1044942872669356092) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9346855575561) (lf 1080980471888609364) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 131948911951918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 96766553096206) (lf 14564368585) (lf 14564368585)) (lf 7852630077)) (node (node (lf 101715094462613) (lf 8264961079325340647440) (lf 101715094462613) (lf 101715094462613)) (node (lf 12752191664) (lf 1144050653250650164) (lf 12752191664) (lf 12752191664)) (node (lf 1990885) (lf 96768432144426) (lf 1990885) (lf 1990885)) (lf 3244337)) (node (node (lf 31338833174565) (lf 1143997876691959832) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 8855446078252865290324) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465800) (lf 6789203551122010554406) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3416479))) (node (node (node (lf 684626317392527492) (lf 131954482479150) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32439284441139) (lf 123151745138728) (lf 32439284441139) (lf 32439284441139)) (node (lf 696403) (lf 7010528434717234380808) (lf 696403) (lf 696403)) (node (lf 1117027414004498644) (lf 8781713136357328388164) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 97316511015049) (lf 7822104113566684741648) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639129) (lf 1144024264971190318) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 7010591488410552565774) (lf 1827037) (lf 1827037)) (lf 8523751521)) (node (node (lf 1532059) (lf 7600977371862391160848) (lf 1532059) (lf 1532059)) (node (lf 8412634141899923931268) (lf 8855446061760190873654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 134152767569976) (lf 7047258149) (lf 7047258149)) (lf 3342661)) (node (node (lf 57728186064937) (lf 9150485864056349065240) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028331806735) (lf 116008006680590) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177957) (lf 8560226090190170095654) (lf 16175177957) (lf 16175177957)) (lf 878304191582781456)))) (node (node (node (node (lf 1597587) (lf 1144021517937393688) (lf 1597587) (lf 1597587)) (node (lf 11879620749) (lf 837756396002148382) (lf 11879620749) (lf 11879620749)) (node (lf 62127843434573) (lf 122608700391484) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796814) (lf 1062946276330930224) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9731940491) (lf 900822190994817082) (lf 9731940491) (lf 9731940491)) (node (lf 31339638464533) (lf 918836583665713192) (lf 31339638464533) (lf 31339638464533)) (node (lf 680007) (lf 1098953083654209544) (lf 680007) (lf 680007)) (lf 66528440295481)) (node (node (lf 14295408787) (lf 927820693310341136) (lf 14295408787) (lf 14295408787)) (node (lf 173726931304500) (lf 900819985864507444) (lf 173726931304500) (lf 173726931304500)) (node (lf 761941) (lf 6567779561946705330196) (lf 761941) (lf 761941)) (lf 3408153)) (node (node (lf 105014032031887) (lf 711652306692849688) (lf 105014032031887) (lf 105014032031887)) (node (lf 128106595147973) (lf 9372026955618059157562) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 765702100633337892) (lf 16040927463) (lf 16040927463)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 10939170856) (lf 10000375941) (lf 10000375941)) (node (lf 34637904994319) (lf 6863008537417445982238) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192721) (lf 639585917903945736) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161873) (lf 1044936275599523896) (lf 7584161873) (lf 7584161873))) (node (node (lf 87420906365063) (lf 927853686511222860) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407757334) (lf 1144030862041055272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 828739301277106188) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1007675)) (node (node (lf 12282224791) (lf 819734300642934800) (lf 12282224791) (lf 12282224791)) (node (lf 17114325175) (lf 1117004865827602484) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 91270471270436) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 125355399856260) (lf 837753097467314200) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262138234951729288) (lf 9371900864724097204300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205353373736) (lf 936838887815741476) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 136352529055784) (lf 11208417415) (lf 11208417415)) (node (lf 26941189333009) (lf 9150593953745941037086) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709085556881) (lf 8560027915313891016712) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085497268139327664) (lf 1044949469739221052) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 44531361898505) (lf 1117015865977405536) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 918834384642424878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 104463134605326) (lf 16711950553) (lf 16711950553)) (lf 140204578824383)) (node (node (lf 119309428007049) (lf 7527109330774125920272) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 9150422830154240180278) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 130853293113386) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 26940786663433) (lf 9150404799263056248856) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 9372026969911710318676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742763) (lf 828753594928267302) (lf 7315742763) (lf 7315742763)) (lf 3473791))) (node (node (node (lf 900803498022609030) (lf 116561319460916) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1089971177395601554) (lf 100059182432296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 7674638242969750470664) (lf 1728659) (lf 1728659)) (lf 134706416615636)) (node (node (lf 114908697043081) (lf 9371630615761105649680) (lf 114908697043081) (lf 114908697043081)) (node (lf 136351858475160) (lf 1117004865827602478) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810587) (lf 1044913185855340558) (lf 1810587) (lf 1810587)) (lf 8121098337)) (node (node (lf 12550627475) (lf 9371864802941729341456) (lf 12550627475) (lf 12550627475)) (node (lf 5302198343) (lf 9372026953419035902006) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 15570108476) (lf 6778560549) (lf 6778560549)) (lf 3375437)) (node (node (lf 89464347826477860678582280) (lf 9150503878454858579992) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100949364644900102929432590) (lf 16376389748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 828755793951522858) (lf 1957999) (lf 1957999)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 1138821) (lf 107212584583192) (lf 1138821) (lf 1138821)) (node (lf 10994736881380318601250) (lf 9150539907251877609496) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967695) (lf 1044957720103157796) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332567834702) (lf 1062942977796046890) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10403029131) (lf 139648916504628) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 116553870114856) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 828737102253850632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130803)) (node (node (lf 936845489248256140) (lf 7822131135164449013776) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638576115755) (lf 1008922871206674478) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 8781505941087655018510) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 14765211788) (lf 9371873810140984098832) (lf 14765211788) (lf 14765211788)) (node (lf 13893165191) (lf 8265060181606887161914) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 130854635290686) (lf 16443613413) (lf 16443613413)) (lf 3440975))) (node (node (node (lf 2483101701) (lf 878304192522305566) (lf 2483101701) (lf 2483101701)) (node (lf 129754184630436) (lf 1116979577059868702) (lf 129754184630436) (lf 129754184630436)) (node (lf 53331750412305) (lf 130856849883196) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 828760191998033970) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758505101) (lf 1008908582051905594) (lf 13758505101) (lf 13758505101)) (node (lf 64325524299797) (lf 1008916274136809512) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777875) (lf 8560226073697495678984) (lf 1777875) (lf 1777875)) (lf 136905641238745)) (node (node (lf 1237015) (lf 1143993478645350416) (lf 1237015) (lf 1237015)) (node (lf 34638576082975) (lf 918836583665713204) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832804045) (lf 747678906030800916) (lf 14832804045) (lf 14832804045)) (lf 3359007)) (node (node (lf 999903581552427150) (lf 9150296712871999160344) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128107132035269) (lf 8855365006862502707272) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 6789203550022498926628) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 102265520603176) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 8264979101420431556638) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858316945) (lf 9002650693891923230728) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107185) (lf 9003056044246666379320) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 711647915559436422) (lf 1117004870861127756) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107859607) (lf 1144046255204073512) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1071933684510588940) (lf 5973385241) (lf 5973385241)) (lf 16846315707)) (node (node (lf 10330428896601853558792) (lf 954842291477315600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200551833759) (lf 1080980466318344244) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958095056) (lf 134151425392676) (lf 123709958095056) (lf 123709958095056)) (lf 3457321)) (node (node (lf 88859811084653856798556166) (lf 1143997876691910680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 9372026965513663807564) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 8560226089090658467876) (lf 132506789388489) (lf 132506789388489)) (lf 3162479))) (node (node (node (lf 40133852274697) (lf 107214597963822) (lf 40133852274697) (lf 40133852274697)) (node (lf 1369155862660497424) (lf 3490037800) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 132506252353681) (lf 7010510420318724866056) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224480056519836713138) (lf 1071984262045827132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398537) (lf 1144050657881211000) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772715033) (lf 918836583665713198) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 738668408241160206) (lf 761931) (lf 761931)) (lf 1148553160883421374)) (node (node (lf 972878684850667656) (lf 9371783738148436525072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97926681115941660810297348) (lf 7822338321638029361206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 101167015591986) (lf 1925283) (lf 1925283)) (lf 3522871)) (node (node (lf 31339370061861) (lf 7822257240352062128152) (lf 31339370061861) (lf 31339370061861)) (node (lf 130306155323533) (lf 9372063014101892137072) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 882796790993616934) (lf 16040943819) (lf 16040943819)) (lf 89619861667856)))) (node (node (node (node (lf 1204359) (lf 878304192119652376) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 9371954879332323426328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191291231262545068174) (lf 1044957720237375526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110621361578709332299202606) (lf 801737494722134064) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11476787339) (lf 918841538581725238) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 139646432870440) (lf 64325524299827) (lf 64325524299827)) (node (lf 8117540287063797563540) (lf 9002839845076273135624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114783987)) (node (node (lf 10403094675) (lf 9371657637358869921808) (lf 10403094675) (lf 10403094675)) (node (lf 138001528610987) (lf 1080987063388209198) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 8560226076996030562318) (lf 2056347) (lf 2056347)) (lf 3244301)) (node (node (lf 34636696870935) (lf 9371900831738748370960) (lf 34636696870935) (lf 34636696870935)) (node (lf 44535120437257) (lf 8265096210403906191418) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 134155988795496) (lf 16443547813) (lf 16443547813)) (lf 3375445))) (node (node (node (lf 2483200005) (lf 954870333990141982) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 819741997224329246) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388905489) (lf 78074452492296) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211049) (lf 1044932977064640562) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171471) (lf 1144021520219095098) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1080976068271767592) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 9003056017858387312648) (lf 2023635) (lf 2023635)) (lf 1121531563521933528)) (node (node (lf 10268893331) (lf 900799095143514128) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672815) (lf 1008916274136809524) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 9002812830075578630164) (lf 778319) (lf 778319)) (lf 3490079)) (node (node (lf 352291) (lf 819738698689347608) (lf 352291) (lf 352291)) (node (lf 128107668971721) (lf 9371954905720602493000) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 828752495416639524) (lf 66528037642313) (lf 66528037642313)) (lf 3473761))) (node (node (node (lf 9597689991) (lf 113262784528424) (lf 9597689991) (lf 9597689991)) (node (lf 34637770711055) (lf 9371846796239801221150) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353743) (lf 101164197019656) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 1062953972912341052) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927828394321764486) (lf 1117005970372755534) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505322675) (lf 112155286732846) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 90169483231246) (lf 5973286937) (lf 5973286937)) (lf 958525)) (node (node (lf 10330573028832560988168) (lf 1143993478645448720) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12752191664) (lf 1144037459110920244) (lf 12752191664) (lf 12752191664)) (node (lf 106994141370981130044981282) (lf 127554489745446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522863)) (node (node (lf 1035927981061849222) (lf 1008889885857579032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 9150593980134220103758) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621465828) (lf 7674638259462424887334) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3449251))) (node (node (node (lf 79791760605869319544422404) (lf 113262784528430) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174686353) (lf 112155286683688) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 6494019600652427411464) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7852433461) (lf 8781713133058793504830) (lf 7852433461) (lf 7852433461))) (node (node (lf 10035389090457605750792) (lf 6862873421732043227152) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524279119913) (lf 1144016568389681198) (lf 66524279119913) (lf 66524279119913)) (node (lf 614427) (lf 792711603769704462) (lf 614427) (lf 614427)) (lf 1040481)) (node (node (lf 1302683) (lf 8855337954478412857360) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 8265096208204882935862) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 134152364916786) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 57728185999397) (lf 9371783742546483036184) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 122604673794056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 1071947978161750054) (lf 7584194637) (lf 7584194637)) (lf 107212047810576)))) (node (node (node (node (lf 1335435) (lf 1008913529116033048) (lf 1335435) (lf 1335435)) (node (lf 11476967565) (lf 86864505929758) (lf 11476967565) (lf 11476967565)) (node (lf 1712209) (lf 1098994319367241776) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 882802288551755824) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9887797105876965343236) (lf 1080971125167358006) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286629) (lf 1116992771199516712) (lf 33538930286629) (lf 33538930286629)) (node (lf 729159) (lf 1044909887320457224) (lf 729159) (lf 729159)) (lf 16577781943)) (node (node (lf 1220629) (lf 837748699420753936) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 1144046255204073518) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321741) (lf 101165002326036) (lf 6510321741) (lf 6510321741)) (lf 3457297)) (node (node (lf 10551960982613777367054) (lf 9150666003643397701648) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135164195684672269221896) (lf 9150593969139103825978) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 7674593222366639472676) (lf 7449944167) (lf 7449944167)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 1144021518340046878) (lf 10000343173) (lf 10000343173)) (node (lf 34637904994343) (lf 1080950779504132126) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 6493893499862860808200) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194665) (lf 8707718984583891894322) (lf 7584194665) (lf 7584194665))) (node (node (lf 43433863667727) (lf 1080973874818842696) (lf 43433863667727) (lf 43433863667727)) (node (lf 93694038668630720082395158) (lf 1008922871206674472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023623) (lf 738667308729532428) (lf 2023623) (lf 2023623)) (lf 1121531562716496056)) (node (node (lf 10671546515) (lf 1080943082922688528) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 954875276826345524) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 936830091722719252) (lf 1827023) (lf 1827023)) (lf 3227941)) (node (node (lf 1466531) (lf 1116976278524985368) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769540) (lf 8265096220299510841420) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 9002839860469435924516) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178857))) (node (node (node (lf 10134610055) (lf 131952334995496) (lf 10134610055) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 8265096195010743402526) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132505178579145) (lf 6125057697579801018376) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587504) (lf 1062957271447273532) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 26939175854093) (lf 1117009268907638868) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925158) (lf 136347495333934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 97866064740366) (lf 16711885013) (lf 16711885013)) (lf 2089087)) (node (node (lf 101715094462601) (lf 8855256889685120040976) (lf 101715094462601) (lf 101715094462601)) (node (lf 1507504) (lf 7379535399074901999670) (lf 1507504) (lf 1507504)) (node (lf 1876163) (lf 11408998442) (lf 1876163) (lf 1876163)) (lf 3326257)) (node (node (lf 22542605918217) (lf 6863008534118911098904) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 9150593983432754987092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621449416) (lf 801731997163995174) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359103))) (node (node (node (lf 7379382255801213173892) (lf 136352529055790) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 133603213631667) (lf 131948911902760) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 7674611221371986198536) (lf 1745107) (lf 1745107)) (lf 136355885498596)) (node (node (lf 114908697059465) (lf 8264825971336519286800) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 954875276826345518) (lf 16711622839) (lf 16711622839)) (node (lf 1810643) (lf 855761998687207438) (lf 1810643) (lf 1810643)) (lf 991345)) (node (node (lf 10671579283) (lf 8265060158517142978576) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 9150593966940080570422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 12751192124) (lf 7315693637) (lf 7315693637)) (lf 3375433)) (node (node (lf 57727649128457) (lf 7822338305145354944536) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465414) (lf 122605076447246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 9003074048749571244070) (lf 16175177933) (lf 16175177933)) (lf 900827137522073616)))) (node (node (node (node (lf 7158066364012550996100) (lf 107212987285534) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906250917) (lf 918821190502776862) (lf 15906250917) (lf 15906250917)) (node (lf 44535523155985) (lf 127557509644348) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144046262788374734) (lf 1071953475719888944) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1155211) (lf 900827140340645946) (lf 1155211) (lf 1155211)) (node (lf 64325255864357) (lf 1008908577555300392) (lf 64325255864357) (lf 64325255864357)) (node (lf 974919) (lf 7674701293364533772296) (lf 974919) (lf 974919)) (lf 8121131113)) (node (node (lf 10268876933) (lf 954842291477217296) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 1008906378532012084) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 6789140490831622602772) (lf 761933) (lf 761933)) (lf 3424537)) (node (node (lf 105014031999119) (lf 711652307498156056) (lf 105014031999119) (lf 105014031999119)) (node (lf 128107132035271) (lf 9372062984415078187066) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 792723698397610020) (lf 16577798375) (lf 16577798375)) (lf 3473751))) (node (node (node (lf 11074117765) (lf 4496719912) (lf 11074117765) (lf 11074117765)) (node (lf 61027123601455) (lf 8264961087021922041886) (lf 61027123601455) (lf 61027123601455)) (node (lf 101553901283135817486237712) (lf 7010402333927667777544) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584161841) (lf 1062950674377441336) (lf 7584161841) (lf 7584161841))) (node (node (lf 113809185431687) (lf 954875282128011340) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015777091763) (lf 1080987063388209192) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 882782497342455820) (lf 1777753) (lf 1777753)) (lf 8523833403)) (node (node (lf 12282159239) (lf 837748699420852240) (lf 12282159239) (lf 12282159239)) (node (lf 17114325151) (lf 1144026463994478644) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 97867541135396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211559)) (node (node (lf 30239724216359) (lf 900803493190025240) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769480) (lf 8855446073854818779212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803303) (lf 1044925280483246116) (lf 136905372803303) (lf 136905372803303)) (lf 3342697))) (node (node (node (lf 13356032135) (lf 139648916504616) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688745) (lf 9371954882630858309662) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 6272640657369000624136) (lf 132505178579089) (lf 132505178579089)) (node (lf 1990771) (lf 1062963868517138492) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398543) (lf 1144037461594194016) (lf 44533509398543) (lf 44533509398543)) (node (lf 1515577) (lf 1008906378532012078) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 107761669537806) (lf 15101272217) (lf 15101272217)) (lf 140204310388927)) (node (node (lf 828746454143238280) (lf 7822257235954015617040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 9371783759039157452854) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 11811651632) (lf 1892547) (lf 1892547)) (lf 3408183)) (node (node (lf 57727649128487) (lf 9371765728147973521432) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 9372062998708729348180) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 7674674288259443916838) (lf 16040960235) (lf 16040960235)) (lf 3506559))) (node (node (node (lf 900803498022609028) (lf 123156241842228) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1089973376418857106) (lf 102258474123304) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 8560081958509419560968) (lf 1744981) (lf 1744981)) (lf 136355885383892)) (node (node (lf 114910844559501) (lf 711647909048991760) (lf 114910844559501) (lf 114910844559501)) (node (lf 1531963) (lf 1144026463994478638) (lf 1531963) (lf 1531963)) (node (lf 1827019) (lf 1062927584633257998) (lf 1827019) (lf 1827019)) (lf 3187075)) (node (node (lf 14832279693) (lf 7822347307946563190800) (lf 14832279693) (lf 14832279693)) (node (lf 13893181639) (lf 9372062982216054931510) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 15838576700) (lf 15906709733) (lf 15906709733)) (lf 3391821)) (node (node (lf 1400875) (lf 9371864807339775852568) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 1004393987374891044) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 855777391849996330) (lf 69826572574799) (lf 69826572574799)) (lf 1080971122617221136))))))
set_option maxRecDepth 524288 in
private def p23046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcec09e81a29d73139475c40bd827602f276dc17901720682763c4c708ea3b1a3b3c76f0ecd3b663468ed789c2172c35b47d78fb21f5a76ac5cb0cb93b4e0bd853b1cfe0c5409b813d04f93b4609081849d9f053c14c814886830d0409e8e7e9d270d0c7494ecd82da1af4299812d04ea0c8c18487690faa1ca40c94ecb823e046c00f4e998a6a149474c4ec986fe0efa3c8c27505591de63c887d50ef13afe27282fb1d7d3b1e243814b1d8b1e443ea871c9d871b143448ec18a720ce43714ebf8262058a75ec59d0dc13aee34485390b7e15bc36186110dc13ae609a81629d6f11dc3398e910add1cbe3d8872e9d6b04d434a82d8976b14d45da4eb389ae1aca758c4cb0a7d06ee01981ba9d5f1354294848e9d5b149c1b5848e9d4f16a42d384bc9d3b17a430d4e938d8a1a5437141cf836616a40e747238f621c8a656c57f0b9d32ae2c085ce835f06bc39a4ca18b4632823b8c1b70ee1329e27084bc994301640e845d9836e176264fc5df045532260db8278990b168c63a4c7d818e015c25e4c7792461bec4904c698b3a186a633c1250a52061a624c1b70cc209f2615c1b70cca09f23b9c7a70ee52c9e2bf85fa959f08143994a6f82860bf24b5c59f0add1f361c1801e8f8b06dc007827c8ab706dc2ad856303a2003c14047bb8e6a06bc1314771801a00540e8855d05011dae26a84bc8e97190c2e841cf80be073a35cc0451d251ac635884ab0d711d263e687ba8e7b18fc1314725867a186a384c5630c351c1e11f8262833f067c06347038c6216da380c5eb0a211bfe384872486f306c42c581bc8043325401086cf19590da61ad8378863b017c25e40998b3a1742041c59d0b9d008604c80830432085c6158ca90042177465083eb07aa2b3a0d7c7d30ea50266041809918fa06c40d782ff06d231a418e81cd001a01643108c43048232aa1b4c09918fa06c411d82391956310c0478620863b026463e81b10ab616941078cab011e090462141c58392072c006855b041d06be04182170b1e08640d881bd185632a40108047008632841f583d5164e05d40c040838b1e02640d88083045200fc0de408398ee163c0d88c9501060bfc1828c8518f600240de4083844630ac64a8c77035e163c01081b1037a001418e8c77013231f40d88e9d046a07342d28caa804306c40e2802105fe020c0de80090dfe32b41b48c7b0432321463b830519291bfe0d88083037a010c62482a71929020e0e280210362162c2c78083195a31dc64a83050536321464482ff0606327c15f827b04f219840888cad054e31222ecc11118f508c638387c4840b1f4439e41c5835e31dc10c808386d2176465640218bba328404c8c7d03621c0c2c581bd04460864004800b0042010c64a8c2b18ee312404182a705320a346568c89190a198413e82af04620b041028c690e921d2c37f87010e7e071433b81df0d52329a381c369195a32a436a8c948bbb06c40238ea68bb332a404c8c7d0362085c64a8c2b05360a3c1538c89190a312402181bd0aaa16142c88e79194e32841f582c1057e0f54634876b193d0da6654809918fa06c42c781bd0012002c010803f008e010c6158ca107d631241ea870306d217642ed85dd195631dc64a8299051a3224642866118f609f42b7830b0582167464f8c69194e1dae0ef823714dd1c0e3b58ca886d332a42bb83d506b2163c04c81b10be21f0c381877106d211fc08c8c9505320a346448c850cc225ac13e86a905f219744fd476b8c7631f23a0c7030e8108c663b8c7d1d3a08c41658c9e87e3098c103c73d0fa21d42102c205040e30ac2ee8223195108160418204838b07142ca859b18ce15bc65583d50bbe32a218ec083063a08141f8876a9d570d6c023859106e93aa61ad80470b220dda1f8c7d10e910fae1f884f907d53a9e2c881bc9d4b3a3c0c44ea389aa1c36294849084131f343b84099843a30ac10f8ca9192a084463b8099036206f42c786d51959026604185dd035e06c40048021008e010c6508c4906b215dc1ea80990e1a1c3c37f87030e921dc4104836905fe0c142408c85195a31ee330827e8e6f1f3439b4c7580b20732633c70d01312ed629084d30a852e9e2ad85fa97431c4c067c7d90e4d0336066800d019d25ae330867a885b25ac5da8c67085a10644c1496b9742319c4b7841d12d52e865d08ba5083e2e9a5d0c43508522e82637c94d0cde26325dac43b085e10945da4c6792ea25e4211896898bf319c62f8c6f046e31d2633cc7b18ce08c46304c7b848608bc63d4ea1811e178c1074e9f84de02940834e9d98d231f41178c768baf14d426d84630a8502f605e8e968bab175c2a885d498bb077c0e98c5c9d3714d474cc4dd0a893a5e0b781a09d1714dc745439d87560e7425e4e958bd21872364c6c90d8e15ba1e0c179003d0eee1e084a907753a4e1ad848b0b1a0de2748c5e70bca1442747c17102e6007a2dec4e302cd16ee3ea87908a9716f42a585ba87b30f0c1ec4e8d8a6e0dfc1e28441081d3a2e1bf84129d131b143724e878a6a115429185409d0b1b14332827e8c4317a4107461f8c42156c30f4e83829e3a0639387d90e350c4e17c816989ca059a0afc169095a057a188c3130a1e0c4273fc17b034539f613a82ba9cf704ac08c814c811705bc0d14087810e022c2884e79822209f273bc1ab0375) (q (ReplayFast.packedGroup 6 0x3b2a7d4c6890dc109de13b86669f4f12ec0b34fa58f121eba7d1c13102cd3e8624385bb0f560b0a7cfc4a107f13dc6191816d1ee13da60998f689f3b13bc0c84f9b86fe11ba73dc4d31cf50d1e1a381a29f3304ac171814c9f2f01041ba4f958cca39e27c9c71f0f0d03160628e969f2312ec0d14f8f88961f421ccc37d01661e1c3bd83989f1b136c2a24f8b8a3a0464337848686db1354339836d09193e2602780769f0f0d147c2c6c50dc53e0e3c4872c9f0304647634ec59d8a051a7bfc5251e253df60bd81a89ef700dc03b439b87361de63bc8482878f02841e347878e561e1c3e44f799e2a1b82204ce9108120f323e8c37f081d0f1e1e383e8827f04fc3e847df8fbe1cbc0cb47938f52033c0c843f79e1e0fda3c0c7810f253dde051818a9eeb14942a24f73826e007a33fc58d06e919e633f85550cf13d8626e85489ebb14942a34f4b9cee06bc134454f89de0fe208ac1370229000e001854e9e6b1a543714f018b060dd2774c3c307ed3b7e02283749d6f0dfc1db4e7b8a42151262ec2e71eb91f6601b803b091d1f5602a84bc8fa7161c2c486af096e0eda3e8c139003d1f3e20e85ef07ae0fdc0a8877c8f9719c475b47c98a5e3d823e3c6851e691efe2658ede8f6b131c73d47a7854e3d2a3c1c44b0f0514b62968f00837715f40dd43658a763ba20e2c1b50389071e0ee8c5c832b14cc0ca41ad835a071a1acc35906c90d9e1ac836687f314bc1fc448788ea121a241c4750905122623a8488833314cc0cc41918a6606420cbc533032d1b6e29886da87ff14bc1ff43fd8a5e0ff21fbc52f07ed0fee29783fa8e6b1f4c39a47818f961e0238bc7cb0e2d1d1e3e587468f3b1f3c3ce47458f9e1d123cfc7d50f3d1dfe3ea877e8eb31f543ac47a18fb21e823b6c76d0f911e963b687be8eeb1db43ba470b8f4e1c2a3d1c7d10f8d153e3da854e89e71e9427947a18f4213ca3cfc7a309e512963cf84a48f3b1e74252479b8f3612927b8c12d032714cc0c9453f89960b0e296853e8227198408982c304f93dbe0b78f6d8262068a75ec5391d79150e29a85429e77139479d4eb985f23ae213cc1b704f13abe23b8eae994306cc6504c75836631d205ec53b01793a5e29d8e969d4306d47504c7b836e31ea7b5c5a51d293a2629c8e889d0b06dc7424621836a18820dec1b103790dde1ad83768ccf11ec333411588fa04520e8c1b303a1151e29a85468a8b14d42a245418a6a15020e6c1b30399072e0d981ca839306cc0e4449388ee124a247c477091d0f361af83cc86e70d6c1b9437586b60dd2207c537081d152629a854887130d741c4420f836a083a208c5370821103629b840c882714dc20944158a6e1052374c5390dd11b8629c86e08dcb14e4372427f836e09fa140c1b7050109f60db827c84f706dc13d4e79836e39e2189c1350625069e29d81a6834314ec0d041a38a76068a0d2c53b03491b8e29c86e28dcf14e43734ef18d1e3bc2642c1b319093a1e26d8e869ed3007c765812f02c13c2e29285351e153d9e01d83e89ecb029c0c341a98a7606a2045c53b01153d8e29580a703053d860c884ef07f13d7e00781249ebb04ac758c4cb0a5a053c3d68eb09deb04a477a4f5b8b961aba7acc03500e93d5e2ae85ce9d7b1a4c75e4f558a52028c09181829ea714a40c28187024604747a8c09d003d3d3e29b837f09793d362d6839a9e970a841548dae9e931acc35b86711d753d1e3b487289e8b06fc6a64edb8a763b6a7a1c3a309793d062c285d09cff04c473f4f3f8a6604a40c94f3d874201f23bdc7cf0ef53cee34682f90d6d3ce612e81bf1a91121623a84849e6f141425e4ef986fa0e62382c6890d65000e00187a70e093a4e2bf856e829704a40a547b180ca053a3cac5391d251e0e1bf8ef88edf1ec43ca47198ede1c6238ac71f0e2905463ec8782828f054424d81469e6b0cbc15e4c5f80d6317a756c4771d593cce25684bb0d653cc634585bf0d5d3cbe29c86890dc53cb63ae87a88e9f1dbc3a742bd837e0af23a6c7cb0e990b5e1d084bc85ab0b5425d82d69e5704a47634f29824204d426c81629e4f13ec27e83149e4b11d43348486868314ec1a04f178a6a3c5a791c40701993c8613883569d4711dc7514f1f85763c76184875f0ed31f543b44f1b88ea0d8c241475d8fb21d7278cc5250a763c5e26f85449da314a476847998fb21e642524f158d1e1a4c2b7470d88ee1c32789c53508c2136c2a04f1185163502787c7dd0f131f2c3c44f0d80ce053a73ec68305ca39f2785c4670a8d3c2619f853b0d8a12cc3714e7f8a760d1473f4f0782de3b72043c087003d3c1634686b29e07019c0a44eff8a763bfa780c4c9087214fa259c4b309763bfe19b8e7e8e631dbc3984efd9ae2360c14f8d428a87148c22e85428ec31f3c3b047ad8f5a1c7e3e7871e9df71a2c343856e9df318542064ef78a720cfc371850f03453b7e296816d0a7e1ea43ec8129064e3b7a770c539067e022a393cee10e4d3bd6265852d02da3bac0c94ef38d861b042b74ef188f61b043334eef849a387a776c5390d8a0d14374449188ee1242246c477091909e608882789dd73a040a54ee9827601fe1c184bc80fb01f4002807e9d77171475d474b8b3a15fc3a54ee78c22184c2b74ee589ca058a771c2e305753b863ec87a89dbf1c9c0c94edd8a76) (ReplayFast.packedGroup 6 0x2fbe5f781e918092fa65f48bf103d2301a5f4c1eb17d130061d9807897d730045f581f118292fce0598bf297d307dc5f450dd8b4a072a86dc0590391436658b86ef21af1bb458745f18bb617c286acc051826074c60650d3806e01e2866c5a32199434602981cca177014c0e44c1980a6303e2d181cc981330646094bff981242ec5ff81eb181d42ee0ef81d3180d30266008c1503b2302260cc6cf1831288651090ba9437286c514832d1531286e199832f1435288629b853b016a02c451050cf95821bbc56450cd839a004c2b750cb80964302864c0530b4a0732863c5370a76013c06846318c6243162cb85b8a187013412990c08917122c7b150c18b3606b285fc08f0c4142f63d48fe189823f8285dc5370a76285c0598a70a173249c3778920a16f1e943a150b58836246a63ac5a518e942ce27286b685730a6414e8dc4856f0ae425182b6a1631384272807a82a7054c80d50af804e39da856c02b1ced42ae0268599040f08e41328207035942a60528180a14f0df421083f8a14b177c2fd4f6980a2054c8494f63875a160c01d837681d7107c075410f8afe161c357408d821e023400f4f558a5602b40c4409d824214a426c848f092216347aa81831ec602741ba80731ed20582851c20f011208b2850c03b0b060eb41ba509fa13e0b8417189b6a13f274c1738a8ca13b0bbc17282f1135d426e136861aa133048424748578dfa215a844c27106a5316654585af1501315e62c81eb03be07dc62b4c5998b207c40ec8c6098b3422462c50978c2a11ac32e509598aa353c0eb8d44a12700dc03d5091881e1872847c1d903be367a846c6431959422e21b842b11893e862608fa08e4f13043934a2b86460c84515508983ca3642843cb4d172e09d45bb4fad8b4a3eb2479c8f3086610f44fd48f391f210c4479508587f6139e27382c2a1071b9437386931de54206235907f8cba101c32b507d8086011c247507b8abe159430e50798aa6187283bc52909193fee26a8ffaa0eb14a4812507386d60ee2838c6ef16a913ae39687890e5614cc059837d0f3a13ac1fc506f82ea061a836c6f71695199613d86650cc61b8a757c27d1d5d41ae33b858d091d41a627d84fd062d419e19f90658dd62d3a831c3cb003d3ab626a8eac9abb08cc1208d5c9aa708e46a95061867e0d4a82fc32f07ed3dde29481231eed0fde302837d07860fdc36d505d82de061a7cac3171f2a0c427a9ce8f1ea50f0682481a7034a04ec1e0505b9e2a1b9a0c5c529011641240b784ad027606940c1848f010a010400f4181830213f40c55059865a342282bc0850195403e21c900ea0ab112c30a865aa0a7155413d4ec18d8a3b02828c7a50e75413e19b8352817302e4310504d82f606924ebc31b13ad3b3618d8ecc9e8f3d1c1844f5181463d420bbc465021104560bb8114a07b05b418d86bd207939f6191812d1cfa05b43b2872f0331412e09b8efea09304dc045504782de06123dec5b900da1c2c3de5045880e11ba821c3c307f541060048c489d8f0464763503f889e1854206850b0dc93dce09d8f72a063148c818503d84ea0c8c78e8e7ca0773e442a29039895612b477b50378dd640da7c8c4fd09f60cfc7c89034a06f1bdc4cc5035867e1b8a22dc52308b540ce26d84630a9140c622e8546a05f018c1dc4e7d825a39f27f5c1191fd540b613a8323063638b2815c72f0ec940a67f68198a04f05c40c2502582ea0612811c0a5045939f61918e7c9d8f1474763475b81a2114406342ad890e1d6c156470f8e6e1c3a810c4fb0dc51e463ad8790a03f12b42a2501d8dd61be45cc501b821a05027afc0051ebd40661968321065e293280bc007002a049280aca431e5714547955013815a08b2775c1291dd63cfa808c04506d1403e0338eb08b43146c243439f875e0e7c25e459f8b42167c25e500d8a2a121a805c4c1098e130c4f8500584ea2552801cb4f16961bc45a64fffa00a3ffc14790028ecf1d9c3cb50098a7614e41a450059b0640146b7448586c61212803c6611cf13fae28e8fea8f030d8c3c050058516351a801c2a51a7d3ffe7ff8d68a003113c2a34fff8526350a3b7c03d02491d6e3b7875a88b7116c2a3479186361e427fec1191a5d3fee1bf844b077d3abe0ba8ea486df0dbc0918eae9db30bdc76c47278e4e3f827fcc065028d3fde27085cb076d3fae095866f1fd53fd600380769fe71374782c2f71e093fc62078e949fdf09840774fed9f060ff27f5c2e31d8d3fa60a48ecf029e0a1c18447b185e61ec27f3c0531eb13f961af85109f9f0ccc7e74fe388421efa7f0c51505853f7e30a840c9fbb033c3d4852c9fb7098405880ee9fb30d8c7294fd7819e3dc27eac59d1de53f4e37186e70e0a1adc36186c10b3a16042b74fd1865a3f3e05881969f9b3bcc3704fcb80ca07f27e4c32703293f1e34a86171f85028600380a09d4b1b1418a40a18a5602847524f9d81663e741fd40eb816603aa7e2c0b303213f0e19e8ef30dc53f060328c5c9f7f1dd439d4fbd80ca146462e4fbb8b120dd20bcc179018606821c4c38909791e0628d83d90f02120a3d0c6bd0f413e7e7cf81909f73157433b4fb7826601e2374c6c50dd13ed609a81669f670dfc2064fb180820dca7d7c0b303293ba61be8ee8817f02fc00f4fad80b207427d5c72705853b6e0988edb017a))) (q (ReplayFast.packedGroup 6 0x2dc6845191815204228c7c46317694636295918b815a061a8c4c5f7015a0fb28c3cec7160d46160948ec699bb02dc66e5157a132444c090803b02bd13161b184c50a36120a374d099222614a4090915686871a541a186e8813b138c090836f221242641ad809c82ef09bc0bb409d9d1e02728c1ce5307aa3302257c4af0dc1460670882131bf945fe29291168f9b0d743e6517d8e2603ba076cba101d945ee29983c30166107c7188191093a1e7c39451798afe17328bbc41d016e3e0a8bac621012605cc28846778ab215ac33b5173807e44d27dcc5511f7145c672182a31b6d45be2ab85690ced45b675381d0a2d7155c2af85ce974f15445d346998abe15a434c91149b3315a42b2835f1b3145a62ab855f0b99459e1a48350a2cb15642b085cea0231544808516385d22c7a8b0c08522b9457e5bc832d1625457602780c682ef01cc0bb404586e63ec402281809537019c54d515b808606f28acc3b30ba9455e0208188a2ab044413f5103a2061c6a8a9c1c9039601747535151839a017416c40938126083a3b5c3830ed5453e0d881b50449446e19c911b0a89453631285b118b13c061d38f009e4b1314792514b8bc617ea8a4c26d06ad451e25584ad05b13cd602780749c8b0cf479a4db386961b8a645ce451b6607c4645413985aa0b7409c827ea28b04a47e251438d2a1b9a8a0c26115a544fe2aa85630bf544f64e7831b13d11e8629987a0a27740f454f40bf8672422205dc0bb017d44e61388354a26f17741dd51358b1e06f2751c31b16b1124e7518492837718540dd4387870e1052899c5290a2141ae29b837f0ed5415619e83528e1b41ac3864f7986362b4a478c33906a50f26215843311e106ee0dd90550a160f242e38f789d130ce4744513189f214340c2512f864e2fc2896c42b08662502895cb5700ce2542894c13f1e9d449e136834ea24b0cf41a745f38be615ba84bd0970cad448e19c8350a2430cf41a8511f86720d3a086c16f01160694042810ca23b225444b801e9f370ef47cd83baa23712ac7c243cb86fe0f2a208c411082a0dfc2394aa99246019c5544b478cd219ac5a342eb85d6052a249ceab09254466215896ea20f136488342f1a2320bac1788b20a233274417289daa22f05d405281869f07180c8214e37800a001c0634e31878602cc0c88f8307f1383608e8123003d1dbe0c2876f030d37ee0b9809f030d0c0e1818e0d1c6e0c1472743038606381c1808dfa86070c1c1818e30a22b0d7423c84bca227426426c867f220d444627d850f0305443e13f82daa21b385c71084811a55442e1df83b90b060da2412c04f006a01e23bcc4750a361e7a1cac4cd0a3e0d8c334877907291e860b687a09047208c412801ea21304cc0388160a20f0484386501f834a069c27e901ea20b1a54347827c8a8311442a084a9095a103c28681a0890b146c242410d8276043400f50cd8366433287ec1df21553b1e3378ec68f6313443d8440989f210223e9c57f0fa53e8628a8fa085730a8415c4fd1825a3f423dac2e30f6943a629c90fca11b14948744f8b8b3a42320a9c05102a50f1e29583c6868f04f41a34783898e3e2a0ddc5390f0506ae0d581baa207033c79f510182623bfa831c41308220e1c83146e58d261a3c7798ee70dc91dae23b876a8813024420447cf8786147c3e750ff82f606827f7c0671fdd43c61ad85690aae14a487850a78786429a87ec47906ba139434484bc9c7309ac87e4cbd9c7e32f41ea8e38a1fb029411450fb86460c9c43350f98aca15a42b6855f0aae36ac37988e49ecb132c26388d29cdb14ac7b243e984d6408a053c35b06be14ac053845f07d1396e2b28019041e002c2ab826b014a06f41124cc99cb639b41ea8cc8a1ef135c83b4ea582ea0ce475250998a524262290c4d30a42123287ac35b06ba157c2ab84db08c6173c1db50f385f61a2485950f18cee12326ccc6cb0a2131fe302887498d7180c2ff887898af11947ef41c798ae31fc0e38d9903d231aa877c26b06ad43b60328eb09f5f0c3428848bda146089a459c32b1f5d22c6458841b085622ca458c8bd084222c284cc4d921313f7e1ad835d00e6138c1dc4fd988a6368a6e8c4191fb1368e1af835d1fbd31fe62b8c7f1b46075c6e84ff786b60d747fb4dab8df636aa7fec4d70a52123a719c4d7091d38be272847906ba1a3409a84bc9c530bec27287049b6b0bec77247278e4e064a6d5c56f110243bc2b786f711ba38a400e827f1152002c0de86f711ba1894717834b1c66224c19e88730c3623843008dab1ffa36d41458e409ffb0a141418dc29c6722a413a82af002621540e8887305c206fc6ea4e2f801606f41ad801306a20bdc17d81d110aa224c13a86ed11c21a247fe86e30636135c27d8dd71b5212340ec86a91c5d38a676190ec9b5736ac71482971c6543be2b786f711ba002c00e801306ae0bdc13e8881037a21540e8889310e606fc12f8dcb1b220a2c6e64ffd902e2204005801d11a619f4092866f1ff943b637688e0a1d7232445d836311b10f2e05d83cb081d178685285fb0bc21b82874c4510a8d3ade2258eb69fa713743448fd2a1cf149478b50e597de304a871c3ad07d143865f08be78dde2f9a7f3c6670add081e026820697d703ec7f34be997d22faa86fd0510b6d30561628c078b46072a5f8c16d1e7d) (q (ReplayFast.packedGroup 6 0x1c03c42a9a29a2a3214acd5f03a63532148c29505220aa4152828b1a5d0a5668e8d2d1b8a0a546d44d2d851a0a9c6d64d1d9a3a34841478d2285530a4469682931a750a4615482a3052238d2910ca5d0dd6297a8e9c6f923a5487e37c86eb13294876006800700e9486e31685f09a6b18ac2f84031806200bc0198d34806334840188dba82bb05741da807ca4331ab41d785d4a42f02dc09681969e1b133c78652158a2e10cc29f51ad815a41728c8c0a504d60422562c6ed15893b1668b82791acd114608c8ec50f05030622880c09f6f058c7db815ea00b048483a4f9b8ca2175215fc2bf191138e60b08f9b08e5215e4b09005129116361c083bc82ef16347cb416189c21374239409d801e0054065407380e6138c1359191013a215c71c9101014a05dc08183e9235a001402d813302c2463c2c483bc87d3001c1f44e39814a38e2909ca8d15161bc45474e39a15238e442b815504d601cc081811f02c23a848ef4e7d9cfa2a7a8c7cba7195938e603985bd21de055485447cd8df2463a1f4c08f23bd058603984e302c209ac05283e91c72046c0819209011e1f3250fca250bde287a908c53d24062dea8c7c6fb1589216e3778a6490af09ac0d881b50ab30294112409d813a02940bb409d80e609ac04e918f10ae06c40d985610ab2214c2e781c690af02740d881b30ac21564039826b0b9e071c42b885aa41f04840af520d9152224c46e8881207a20c2905c6f717292fa68a981cb0b462fa2904c5dd037a16141de520795d2481681e8ad2a4071be437b8b74a40348045628ac10dea2b22900d20115861bc455f52018de61bf456351ff8032005c0068f52a3fb1be437586f717c547ee1bc8228a29b2a3c3798a88910b43a44424c5998b23dba833c1bf1511316637c90669663453462c85b5166147e6330827aa3130cfc838444582da04b41918198878b14ac1e28445231147de8fb822d1d4208928fbc04306f206f411485532213023c1074db79b6e36b471a82971c5536de6db8dc5050a390a6dbc283051636da2cfc335221105ce2b0855f030e0604284850302e63b2c099859ea3eb14ec0b78fe49bab0b840df82751ba9028e08f80a303013ca617a8f28a3e7143c0b88086a3e306fc12c51ef89ca1aca8f6c03923cf16140de51c583d642b28ddc04d047206b27f7c16f03490e2675383888a8311dc2a04f0f9e9e41ac2a0c47b0cf913c621d8fee89d310e427444a388663eac7e844a18d060ba415e43ff8f2a1a5410785eb0dc10306060854109f213f420784b9034106560cb81950942128c27784f107fe3c3c36d449b8f52126a6f9c32f037e37ca6e5c6c50dc1349615182a5051634946e990071b9546d61858620a353322413d800f0aba074254dc0651535347e6988d33054a347a8a8c2fb2165442617d84e5026a0c4c75c868d1e763c142ec905f98320b6a742c4671ec1172674286e285ab0b542ae869122a1170e2e485c31de5126e0cb8195093646d2806cf3b0d6616048f64fc382a2033c8dd44978e5a46a43c4849707f93e7637d89ea9f0702cc0678151238a0c7c37385fd1f3920966d588e2883b10747c144098a1a10223e9c4e10fa51dc6260900c84ef1a4413b4485898612122f6c0f11049156e2719108812717b404942cb85960c2c3b8855b041d13ae21284ea87ef10641fb4f778d0a417a7a9cf771ea50e6e261839a9da71a547e141b7836e3b4a87cc53d21f140be0338fe89d5b1bec5cd43c785da43b21b5c4c923cd05261b5836f1d5a13541e38117023a1f348178148893f127c36d51e7887202cc8f351ed8cc219f28f5c5a51d3942f621391e3217947a63628fa8a3cf0df427351e58bee0fba8f1c42723893d560ba8f5487f702dc1fd51e19b5623923e4c42701661324296837d0f52139c0a887c8a3bf08a41bc8224a3bb00740058124a3b7161c33e51d986be0d6c1f751d78df6265a8eac6ef0df62d4a8e9c6ef1429474617387c6a39f1bec8e6c6ef14252f9e37d8be6870f0f141c351c980ca47228e5c06b18b94726173814ea38f004c00c835d018e103a8e2c151019e02cc2a7c197032a12842a745c78252065a1e5c44d079517062e385c10add3f9623c8fe4a3870fbc1f583c508e147062ab85690cf546fe21e842716d946f61e2844507d90dc61b8848ea37702cc7cecf9d09420ff28dcc0b11fdd17e629580ad0bf208b42c883ee9f9305b47e451b7878a11047d944e980ce03ba273c72d019e1e243d484e707f10fee37086e30bfa0c7c8d4819509d213bc1618fa507f53e7e213851705861ea406781511f3d46d627482c2a3671a5419e86e69f3f0f0c0598f9ea36302cc8d7c19123531cb406787890f5242127e4c0b11f91021e2588133010d0e161c284bc9de33bc47734fa789563e9a3a1c09523511b9637286e28b1316241b4467f8eda1d0a248c48f0cfe12428d6c103021246ae22680d0a353040c08480af082e0fe2865c1dd219506de0db81b50621464622c9190a34f17dc137822c872f0df420c8396857b04b419682bca34b16242c3848ca34705d47364f678a5614347b38e8ea34314340c3519f8bba0fba8cec1291d0606428cdc04f003d46665d080ee81db03b40ca48b382da22ca8cbc059018d46568008615089e13e427d840d096e1b828c9c9e508322782774c4191dd13c9628e8f249a13) (ReplayFast.packedGroup 6 0x3e345b182f11e190d5617e8354831700f4520812f13b604a42488b7d0316022e5b889db01162c8226cc4e10d6d124637786eb16ea3a645bd418b8a52225444b85391cf6480c5bd84d70d12346c0c586e30c2e143c3e58ef3091a160c357418b807a29045b680b3025e276c0948e991d86346c5ba8b5b0bfa132c8df816d235d022e76382ed152900f62de808b027641242488b75112a225c01e89571ea241747c884d8807b225c44a85bd007a0d4454a849116ea2dc428a82df0116049c09789db21da10cc78c8b68807b14a40c5803d20b9362e2dd8782931b13847a745bd867e2df477c84919d322dec81d86eb16f905ce2568f74825f3a0c2488b7102e62da40978b6306c63ad429e847312ae10cc0228d8a89b31bbc5be412f82e62da475a8957086612445b8812f022e3e843378b20825f138c2ad8181013e02ac88e812f02c60bec908449182e62da475a8957112a225c090852909b22a54741853d086612442ad898c8923255c5b18473092201a462941738a56225444b8f1716ea1bbc37c8b7d16f61a2487982fb09ca254c0568dfb02e606042de85d09e3314ac8d64ef98dde2dd275aceb51d730bec8774eb5a4223a0e8738b749c930bec7d391ee9c4f0ca430286bf0db50efe27083be97b714ac5ed4da78a5646841f74d319a620c9c1948a289a6328741998aa49a23163c8ad4d0fa20a3b02686c68920423a6a685ce051bd6091467e4c83835a42dc2db4c45884a31143268c831a1d31166888d0d07223112641cc430722342a17cc99b0dde264a12fc68d05f21394806425984ba47c2099c25f0c060962062c133018931be008801701952fee2dd8f24868f05bc1a34bdb82ea462a5a3c1330fa92b6e6378669026d0c1e5a38b510cde2f6a15ac30704860ad456d4087825e021a4c4cee90992145c7d2459f8ba2173c3468ca686130c2457483390b3d0c261848adf067a167e589826d21ad0c261848da713810c2618482af05fe0d246418b110b3e0d2c0988ee50bb22b4c1a5831b04ea262471343099ef21af46418b111b4e27042728689069642cc698833f145a0bfc1579009063e05b41578f710e521da418482b117f5369e69882e315a534c61a58f791ae1347e3258dd49a1301942638e8317e1320e3758b13067e0ce4574833d15be4814516498f89b2048483a90991da214a40af81630302402401d91f2931b0dbc7478ed08f4f07b40f08d928d6737a40ea8dbc8cc7347c3d391708b3f0d2c56986630b3e2c441a5898f15a6087c359898d0cd639224c7cad3069636dc684828f053625fe1528da68b3f2b4c1a586b104d629d449a897f131e34c44e0859f23de2b7c7d382e100c647b46418da9851e36da698c2ed00ca320c1478c8f23da36da641ce2b19060a948f68da6931f2b4c1a586638cc60a824bfcad30696263c1a586b115a616140de821f008625fc72186cd1c7d3426569834b1aa634224c7c98f1a1234c43318d539aa60a2414f8da89aa736bc1498e269a630d2c4bf8d309a130d2c569898f1a7636dc331c6631315263e15c87a71c85198e3318b110aba15541a5826d14ea2c3c2e785b11ae60bbc56946b385de29d2331c6610696198c35984e10d6215742aa826d0ba1263633586d11c85262e0888e79066a09fa4bfc97f13823ae456f898985c229d24bfc2ed14e9172619e86950b923ad24b6c539067a1a5425e85070dc50e6e1b1839a92bf0df421280b32051254e8a885811c51251e23285cb226e071a499c6491ba9247e0ac803701ea3cd2483c57921591fe611d860a8d3b1334212877b0e3e3be434e8f0c821b0bdc34682d8807b00f40864137928e1fe44c681372452263c19c866b0cf23b0425b879512a61bdc37c898b131240fc81d893312fe033448380b720b123d619b83508d6b15442d1867d0d691fee17082bc8ff33a644c481371d8648ba16ac1bf1bc904de16a898b1a1204dc3fc833d24451fe64c582f70ff61fe447a8fd30df6262247ad22313150b5609b82d51e0e241a16acd09026e0b5419e898f0dde354a16ac93312be342409b8ed912da0bdc47a898f244e1a3417b8ff309ba1adc2e2867d0cc20b5247ac7fb0ff2247c7e98d1b11ea262430a85191fc625fa684c137128e257c4c68f19120e19e433586eb0dee263c4c5833d22861854499897f019a0c9c6844f199e0e04de09b922b120e04c478c8ee1245e2622915c13712a6251c4af922b245a2622915c95f2456247c917c6ef131d04de4af8137120e254c7668946a45b3a64915d03d131904de09b898f24531bbc4c48e990dd6263209bc16f1dc204dc7c8876e9f4b3e9416152278dde2622912c05f0399375675d86c11f51247e3fd87f921e638a42c0891f12a63b4c2ae867c923f247c4c586fb1aa73a644c4491f855e43cc71485811d86257c17d84e50ff61fe434485391d7616fc4a38541123e354c3308dd5126516f67658071826601c42de5223931e3a6437a89888fb30b7c1ab44918fb212428a6c57f0d61346e34486e68543346c68c8d83054235c268dd14d1a2e0a6c68d514d85320a9e1538d749ab30f3c1c78358887f18ac1fa843e858f12b41638d5286030c041828d5897f735345fd85a31aa536b62fb83ea9aa7073c0e8805d097934be53c86f914e934b66968d631aa6338a696cd2d0482094c6a44d2d99aa08ec6684d1d801a)))) (q (q (ReplayFast.packedGroup 6 0x2a6c4f7460da43e266a2a6c60d0a9a183a2f9c6f911c115262fa85f28a630df41b187ce818314ac0c3409d81820cfc298809d1d322c6204ec33f013a3b8c298c09d0dda3a643758b14813b030404e8525200102760b780c1013a05cc0d044c1a3ce02f689a86ae813b02f404e80c121ce39ec292876e894b12944d5806714d912960328069137d0306060833f05573d4458986eb1621030606086ef0a320cdc19d833f15ca2bbc53d82ab161a13042528ebf0186045c13a82e1063619bc15644a5867e0aac586833b15ca271c7f58ad8855705bc19f833715de0cec572852915b2061413a831b04f235a2060c309018227040b3c2fb06ad030619b8ae906762b7c5698275067e2c4c34280bd126a0c2418f853b05c61e743af876502de1d643918a7500ca1ed4583847709ae14a48a981850636045c13c82ab1c1e074c6eb40bd866e0cec19f831f1ef63d8c0608adf10e22ba44398b130d0a2b4c3ce875f017a16ec3c18f53160d03067b1833b067e0304252877715c604ac0b38e991629059e1388e8508ce3dfc22d8b19160639ec2a48af315fa14c43428b0b097e059a571c08b1d0a2b8a3bbc4a501823d8c19d833f0eee1bac572477789a204ac3418e7b206640c43bb82710dd62c145868af515fe1e6e29781668eef1bac58b44a5867e3a6437b86ed1631059e20c837d08ea146c1b1879b0f3212943bf87770f12059a7b1c33f1ec6271c7bd89c10dd61bb44e28e8513853dee19f86ef04d61bec58b8337215202948fb8e9f1d2e040c2328f689ec704c419b8e9721de0d2c05291f721513d4637786f916313d2682981bc9e4b316c0ee8d929dc71bdc58b4c8d867a1a5417b8c8d0dc51e7609582751dc5133617a8fb4873304c474b439780ce133409483990d423c920b3c39700c6059a1fbc685065e0fda276c37d0bfe02cc7f68fc489d713ac3ce84ed1f893c0e2678f029e4b02cc212837d02523e4c7864f1f89b63dd2278c129016213c40cc438989561b8218ec31d0711353e229840c964304b45904d3d826a0b6c19a85d88937353c0f78d3c86d702cc1b591e30935377e34585bf0d6d36c678f8e131bbe074c6d84f1f9e3e36840ed8d969e3f07540f38dce9e2304ac8e84ba19ace3c446b842d984fe0b62278cba109e13c7621c87be9e030cd41a84ef989ae3d22775c2e31acd128e28b84a29db70cfc1a84eb5867a450c3098ed29d07004c00e814122291e4633781190f060b8c3c84db5867a0b72646c68909c2170c35b4c71991a31c41268c3a99471e9c6324c59865a485a5bec6891a363f543714b7b9b9a33bc1228df88e9f14e486e874f22a52dd669e81eb1a9d2dc623e84770a121dba5b6c2c521b92da60b8803702492d8e2658b5b82564722590c27502da0c6c78f4ae1825647448158fce952b0af48158fd094833c7415b44458eca1cbc22249db834e069425d850f20690f060e590db0392157c00283c092af112c7d94895a1ce0bf2443c363194522162198fc08f5f01940b6919c8e27132c032825d084e02d407787130e2e05443d7908487c7145c161414587c63c02037c5831f2d00960a2802500dd1f7625e82c922d9055e8cb8f0721b50146028815700e91f667b183ad220e01f23c5c3a906e601da3c2d0e708e51d0e2cc8c828de71abc346868704f916f68ad818086e7444c1b9454f8f0a1ca42a743678afa0d9c7df81aa83073dec03b8035030512162de848487b33dcc25e416786fa0f0c3a183d881873dbc0988e97063e02bc87380c30de6059c440887f16823b6c56989491e0e44047708b1f16522d3c34286bf0c0a1b6c3ee874d04b22a223c0c37d084a0ff23a7c5071f51059e37781670de6048406181311d2e3dbc7708889110e2cd476d86f923aa462417d85cb00e23b5c3588d1120ae032c343808f0cfa161c115416787163dbc37c918909ca1bcc0988e9705f6059c02790ef21a51bce87381311dc236d43c0813121ce1bcc44241fb837e07ea2ebc74f0f15030e87381311d2e031406185d70fb2220443f8ecb110b1bac6da8b4c8fb31bbc2eb46f38de604c47b78db523111f2e2948121208d1e0662c8b548baf1e047b785d7067e221a3c0d0e70262222444086f91109175e0988e970186031476585d7067e3dba2ebc13121ce2d3c37c8db516a916f63c781511dd113a630286da898b1a247c34491826243fa1e6c4cd0cd21e02178c4f70979062e7e484331f55052608c8eea825f179c1e6408b807a29040a48b750df21bbc5bd8b7d1d862d6c045812f064e2b82097cb211d862d6c18d8d76811705245ba86f916f61bbc5be8ec316b61af401e8a4102da2c8428c812f13b6132c045895702520c7c79f8ae10e521cac3df87690e3e105c7f480632321052604589570a4a175c5b18e9916f600f4520849116fa446c73d8b5b16e240c484684750a3a19a45b48b6d098a0f0c3d0878e8117022c2488b7c811705241788b75007a290409789db03160c7c19c8b5b17e21cb438b872b0e3e2b84058812909d2022c5b14149825e276c01e8a4103160c7c19c8b5b17e2033c3d482f116ea46fc28c853e811704bc4ed803d1482062c18f833916b62fc406787a905e22dd490a8b6909961cac38f8129112a11040a4808a89d313a4786825b0fb10bc609789db007a29040c5831f06722d6c5f8872b0e3e04a474c852516f6) (q (ReplayFast.packedGroup 6 0x219a0a0c14901a605940058013032201dc08c827f027a109c344855f0aae12b40d081410d6e06a42e8864918a60ef60338065109506a613f84271022034c005801300ee157c2ab85d1100e192c3248069039a00846d84141829205940098119003a0bdc0a0833f01a6004c00c877c83230464344853902ca138488a81910343007400991b30dce0cfc0a0419182321a2429c84e1222a052406981a91d32059413f813d0aca15a42b6855f0aae17f424a81270aca15a42b6855f0aae06440d084cb084e05b48d84191884e15942b4856d0abe155c4168dab10b23ef4045413d82321a240a480d302ca3a6413f85650ad215b41ae855f0aae064481a813d09c2140440981a989c20d6c005835d1dae172c02883bc827b3a640a480d302321a2413f816503220cfc81a850f027a224c40b800b0032004c03b88b500ce032c43980b5064230fa09ec019002604f406581a88323205c3448539106205b4059812903221cac38f83fb0bfa46cc4498e83097e472442a43fb9062205c094816d0166064439687890aca15a42b6855f0aae0fec3c088b51db2204a1fdc817106204a40b688931d060c8c270895f11690cae1fd886c807b3c1c01e43019aee0c046b542ad81661afc156411984fe3a640b281490eee1afc17f835b0aca15a436586ef102e220408c85130a3a47d4469883109ae123c09480b31d9a22cc08b88930e561c7c78188b51db2236c156c42907f904660b28e99102e1afc0a4827f0aca15a42b6855f0aae36ac46d8119106205b419581291d9a22cc44987290e563b643b4871f116a133c8174119863647d478385291126234c7b282e304ea19bc08c82ac8eef20744708889084e0bfc2b285690a321b2c29f87a90f56033c2dd878311b214a48fa883702da451224acdab10310abe2b2855f227218720a4c49502ca3a643bb87e30ffa200c26585390d120abc16f82f70fe21fbc3cf87e51d0605b419184d7029204da3cfc01900261e7a157c4950eee200c74c81650fc609fc00c8013055e1f943cfc33f0efb032c7f742af8ffa15942b4856d0abe155c157868909963b5c3f587f7225e02dc1be842109cd1dde17f8e5a8a9f1ea41f144958dde125474c8872892b1b5c0b2827f0aca157c3028623092a153c3be879f05ee1dda3cfc60505fe15a400e855f00260a0440681d10f421e7c6ec47a1837e201a3cfc27510151df62af85650c46006400980d10ef9153e36b855f0aca188c00c827f1d32004c2a780d10c0a1df62b282ff0032083c6718d5d04d6358a2a7c60506521e7c2a7812b0ef91e7e19d8d868a9f153c3bec6ef1125153e19486851c4e1f6c3b0879d23a2210224ace990dde1ff2157cdab0ffd069e2b285690ada157c2ab81a19b5620ca0b4c13102d105960d082fb02ca0abc75c84e505fe002c00981a71c5212542e5916700f23e8a24ace9902ca06840d382fb05fe00742b482af050215942b6855f0aae12548f6854f1b56220a2a7c27505b112560d38e4885b336dc16c897f1aa50b666db829b1aa5069e1ad90990ad2155c33e41a186b6426417d85690aae19f435841698032004c4df416585f63ae417f8569003a05940d082d90abe004c42281d102d1068600c80130262032c0d341698fe23a64449827f0016007400c80130192208c87d80b3084e33d467591e303c2076c8be41658efa0bec75c8e9904fe002c00e801900260c7c0b288930fe2109c0b484bb02623b5c411836b111905a675c877d02ca1fc474c8893063e0bec272827f0016007400c801321d2226c35f816900f23fdc22b888f092a208c0b781a0892b145c1e184270a5e05b4059854f1f3e12543cf416985f605a20b2c2fb09ca002c2af8013026a1a3476c8f0500f2073469e81648efb3a6417f877c85b304d434682d88efb15942b4856d0abe155c3be8dab01151df617d8569003a157c00981350d1a073488741a18032004c0988fa3034203dc06543d788320f5a24fc12922f50ff639887e10e5a1e242ff832b093e0ff21ebc51f08ea0d8c26187a10efa1e3c1eb86cd0905204e6d588da8cdb04c487443e388360f8a290c4651fed0d3e29d817b1fc909fe1a788cf0cda09fc1a788cf0a4a446c290427f84fe21ea290c6eb11a109fe13f88cb069e45bc1a788cf06b61484336c6f9119909fe00e856904fe228c1a788cf0abe004c23f866d2382204c4488275109e07446ed81bf10dd204e1a788cf08fe00742b4827f11460c6c4098a6d23ba1be487388cc94db0d3c23f91c1119e19b47218d3b050e38d2409c01d0ad209fc1a7847f2382002c2ab82f5037a1f3e0928290869f1f3c448887b069e232c2b485570cfa19bc40991dd17fa38ba409c34f0aae15a433e87cf11221a3417b8a6d23de204a536c7cf1122155c2b4834f0cfa232c43d866f05ee046469982ed109d26fe0658e968f9f1f3c74c88cc8f9f21ec1a788cb0f9e3fac40947cf8dde23441a785690aae19f471447778abe004c346813d0676073416e434f9d3223343e78e99119a0d3c3bb482d8d1a26fa1a7c01d0ad20bfc13f887b0636135c1a7889104ea29b4416833f1c5a0c844374a6d9d9a22421a7c6890aca157c17b833d23660d3c35b864b0c391f3e3e788a2937f14ec09e9114935715a42b685570aca157c6d547cf9d861dde37788d08eb3105c7ef88b08a03141c28084bc8c1f) (ReplayFast.packedGroup 6 0x1f240c78f9e8567109c45088af0d123e0c3d492150a5a203c44f85cb22a1064629e81190aca15a42b6855f0aae0644761853d0aca15a42b6855f0aae36ac159434389c20eda159c6ef11c9069e0d381190f3e1bbc45741a78032004c19b80cb2099068608c81a10fe9065605b86050666125c0ca41a19d861bbc40140a782822f6c05341698a7a069a053c53d023215942b4856d0abe155c0c880a702321fd400584790026068444f852b02d2203c03b8067056614ec0b7879f1b310ace08c87f504fe006400980c90846209a0b4c27f02321fd4213835b0032004c17d81692132032441388a517e602cc1b585151c5e33643e482b31115068622b8ff6814f468c08c85690ada155c29e85650abe029c0c8cdab115506362938e328283050408c8bdb115905060c888c702820464456827f0686237429a84df068a22e420c818d106a04c41a08e7f0d3106360a0827f023222b443b81a10aca00642af8013031a0344670846711c61874214434598ae43d21a1c27f023222b40a0819110ee0684463835b0032004c3ac910101a2426446b8cdf1fc20d8c3d488b902a20d0a0d0c0af016e124441a4191918e09fc08c88ad028245fc46e81911172206c13f84cb07c61ea40a8841b023222b40d08343906a050413f8019002621dc06880b722ee338423288e283430cdc259904d10ee02bc0d085fd0c0a3bb447341918322235c2949116832345fc46e88c70322121437785fd1d12239a0c8c1172151050608c88ad032205240a0828182ea149400e876e8323200413f8191016a21da0c8c0190026032c0c841a18a3214fc3d48151050106460c888351002050440d88dd04fe109c08c88ad0a3214fc3d48151034217f4140d043118e14ac1a786c507f906868268ce310ee0d1430288e68323050413f8119115a2374400881b07fa05d421385390d8a3f94289853f0f523f0c8f185fd068606820a0c801023222b413f835b028220d487388dd084e426446b8fe10f523f0c8f18191034322641968876832317f41a188e70c0a21da0a0c119220222b209ec5650ad215b42af85570a7a36aa08cc141023204f446e81a1032220d414083550f3e0ff21aac35507fb1bbc473435584e20d520c8c1a10282046409e88dd04fe0d6c00e816d0dde239c1fe881b2132064426d88d711320c8c096872687fb068408c8141027a237428c827f09960ff444c8f71019e1ea416183e3084e231c053880087fb050408c813d11ba09fc37788e7031a0064009833d10ee03442d841a18282046409e85650ad215b42af8557104904f68738141023209fc00580190026206c09e81a11d0e22e41fe903b106a40c440080770192019c211c0b3185d0ff613f8119028204f447181a11d0e22e421185250a6a0bfc2b2856908f2157c47386190d9636642ff91f502d620d40948d8d09da117440041a1823205040a488d70a4a09fc2b28557118e17ec47185ef06b63e348b488b90a620d8c3178e72827b14940a0811904fe134c7858f1308b604f445c4191884e10844008c571171059619f8f6c8283046413f85690abe155c0c885c90b5e050429283fd0292116c78585470cea105c247809504da45241a982df0ba6068418f8164891f0524005801d024a06021e6c50f030d05960b283cd10221fdc1fcc1291a110f362da86691b1d059609b8815016605920d0c84b10a20f3442641418df21af42e488170b5e06440b6811905fe09fc297848f1e7e1ca439687310f12050446183c30ef2147c469849f09e643c43fe849d09aa09c445a84191dd206841fc45b1864e33722d7c5af0dee1be446d45af823215a42ab852502923e348b486030cea363c2d885af0b6a21622d8c8b70b62212a301c6f70cd223522e4c19102321bac17f818d0df2439c00e88e1241a136e17a85c8891f0c9c439419189b6064487385f28323136c24781190c061be4418845b10561f94402835b001615a42ab8013032205244148077105e19d41b180670cd23292301cf0b0be71be441845018dd620da26dc48f0032004c269850104e2032c7f7833f09b50d56783833f06a9140683084db8dd617ca269c16f0a760bfc23c8525092b40ec6cc448f85fe11e424785350a4a125481d816f1b31125637b8832891f123c41886fd1065123e2478ee109760cfc83d86e6891f15942b4856d0abe155c6d590f911b510a63018ce285030bfc00e85691e0e0a0429d811906b6002c2ab90991ede04c40b4833f21de1a640ad81bd0cf60a44061882087fb40cc0c843fb89aa41da0c8c35b00160d7400984db08c206421ded0311cf643aa09ec37d118e200441a841902790a4e1de88068353117c0548dac8343159400c820f10e609341208d54832301d41dc416589a20bcc3d7414989a643c20a0c52b06b60d7c05691e4827b05b40948e30823309fc0a4813d084e034c0b28e9905fe0d6c00585650032157c009819100ee0464408880700d2083c06581cd101202d412e8c43186a30cc61b8471048e1954622411985fe05940a48119027a06440a086890a72445426b80d30016004c03b827f084e0d6c2b4801d0032155c1de80cb03520bdc3558281034206f409280b5186230b46208c39188e0a4c240887c8353157c00981cd0aca006410784270ad200746da8281034202d461a8c3b186630e415882470e2621120d0c8391f7a))) (q (ReplayFast.packedGroup 6 0x1be451145578df2274a2a7c321037e29022a1c6f916a114fe37c894c8a631be483643e389ae1452157c35d00160abc1f186150829145628a86730d5d14be1908e2c8a030bdc2808f048a43469432b85158b0616042464507809a166411c8c828a03160435b44f3952609d454f44ed848a09346f744e79b9a094c70f44df98f2079470d44d394f60cc450b447b8482099223cc1b508f611e426944d5980607ac60f44d38bc63a4a24ec1df093913260e6800d0c41131616290da895f141c25744b3807206f204dc7750e22026a24fc03923f5062628484f71a22062224ec5992375125e01d8588892b15d40ec85990b7112467828c06891f192482244858afe193c2e8447d8476432a1dcc5830771119e32385df0c39118e02480db00d9117601a847908fa02148cd420981ba0f3c10444578b36430c33f860a887f3aac688848c885315442a9861a884710e421e8ba4883311dc89943e38026006406342b989863c6a14fc66307c60ae4690829f1a750b6616c8d531b6d10260078015018d0b666d482d887fb186c74e8c9e87d32d2c37b8b4c87c7198c15c82970536348a1e4c57f21490ef60d580971cad0e3e1878fae84130d141c782090f1a10fa1cbc69112d50dc61cb887306e21be443b437186e2002c1e4845306be0d7400c8013077a21e430a84151a360cfc06343c986e20acc43c83bd872e1bbc439439780160dc4227919510f23d84375887686e321d41cb8e9906e10e5e37b887686e326ac43a436b8c9a4112163c4bb058d0d9e04283e885d7134417543558a2e22121a7c33f13b500ce0198366868b15dc6ac43338d12254a00bc019002d0cae078916084ef0d7c13b42c38a0a102215ac03922690ace6d1800a855f3f6400542938bd245d2140cfc72365028623c8d98802f005c050427f8152469a13bd1c70015052e265814a83c31a2487982fb09ca09fc19e886510c609dc8738ad30df62b546ef8ed71266375468f86150396299c5668ad1084236c46e78e1323da0784010427f8d12254c879886510c62df213bc25b02cd09be34585a32165069e22b8ed4834b1b1c13b40978af239da015c02b0e1e241a015c02b07a6036404b41a1a3aa400a0cacad51612270c7f5808a8323149c1b8418f957e1bb4561417ba3aa2a220b9c17302f636840ef8dc682f707640e98e2282e737d46e781eb1b2d05a647988f7141610d44fc4149879223dc21789f0828315e4857413d9e0e0bf208cca890dde2a3a064cd851ada356c15a8d50817315547ab400b80161be406480b9001615a400e86eb11c20ce43ca8eae8193439c005869b02920a0405cc00b023202e437c88a88173032478580c91efe02e4005811904fe439c44f87f5084a0e5c40740c9823222ac37b800a817302e408c80c9027a22a4292816f0a7611e424a413d819202e4005813d0dd63c24470413d82e63bfc05c40c98df2002a05cc00b0be60464413800b0a4a446c280400b82823a6400540a785261fa2005c00b0282046445480a71d862382053c5690ada155c2b2855f0016204c05c800b023222a435d80a7106209fc064831f066a21cc44980b7025a1a143ef86da8193002c05c86d7014e20c413f85650032157c009908901921ff405988730c460ccc68340b9801609fc3028872814f050474c800b023222a419b817b014e006400980cb0349029e0058141023209fc2b2855f0026029c454817b066e3b0c76e88e1112621cc31181d10c0a37cc42a40a789ba150c05380b90aae159426e85431d0a17ec13f835b0abe40ec30c88e520660ef463585ef1ce902e681d88c8814f13742a18e85023209fc2b2855f0dae186405386ed1189029e742813d014e05a405c86ed115505a63768874827b105c7b040b98aae159426e85431d0a17ec41680b908c63d8205cc0b90dda225a05cc32f01721aec7bb40b9916e0cdc2f78e6e814f17fc63f400b828209fc2b2855f014e063c09e81690dde002c05c84c50c460d042af801303a2131428b841b0a4222ec264887905861ea40a890a7015e09bc69640b98016131429e85650ad215b42af855723c1002e08c800b002622bc336880f067e346c15789db01720bdc7d6884910d241ec2908271113e01ec62f4169823222840b484c5119105a608c88a104fe15942af86d70c4621b430283370682361c436832f111d04f6053853d0aca15a42b6855f0aae064409e8dab118904f60a081910a7a15942b4856d0abe155c6d5813d02323b0c455413d84fe05a409e88e50836065443a4191831e029c0a0811904fe148445882b30322068441391e9106e181440f41a184fe04640a080a7031e148445882b30a4206847618d1b2366227c434831f11160df426480b709ce485a0d0c52106560684457819510d1068626482710342145c1f187a902a2429c05b81a706ae0bec40441a7a1120cd441c91cb10cd068637788c8832314840c881a7068a13244c486ef03410d1629091e9065722ec0ca886a834f14840d342b38a42046413f85fd068a06420d3c82b131220a20d0c8c90d121b1419541919142227c2648ee902a2153a0c7c0a70282046413f81a1034e06440c783451142209c28b86ef05650d1676185650abe188a0c7c6ef031e209c8f48836831f146421382b323d2232443c818f23c61ea490a8fe1103a401446c418f865a226c76c88bb0992) (q (ReplayFast.packedGroup 6 0x439c4fb428da0fa10fc89a84928513088c24f8104850f00e41bc4285807e479a141cdfd048a33ca13dcc8f03ca378a101d0db2176040a100c04b0b321ef20f0ce09048233b20e1c35d06be103400541c18d52174a0d1c51b0571063e32c859d0cb905f611c8dc882f707844dd41798bbe190c634410d9e6604320afc33906a6057c3ca83390d8a35dc18883170d9e05f46248d8882bf0ce410a8d770da23612085c68909b103be077849b1a9503be0778d7303aa3512077c1d903c63502076d09503b2079462540c58712454a046c21320d1006e37c8924800702340d1800306720cd400d826d02f6029e07780a70892410415040a781de262c803855522b60a92046c1a300060ce400d826d1cf6439c0ba8e990a4a40943b7811101de484a001c0c50346006c135826d04b60c7c0988a8b1226299c420883d14fe28640b68fc901621cac396871f0e2e1d343768a8f067a29f40968003014e38dc20480cd021603b47ed809500c6060408b815115121c9c543815f135a319c8dc86bf05d602345408a83151a0e0c270844120e5057e0988a1914fa04b453f816d063e2a243938a87107a21044c741519cf6439c092410b887610f421a8a8105e22a22053ccd719b2336c18282b104ad000e545891314ce29fc50c86ed151e0cf453e80b1107e20ec0538c8904f646a48fc80150012042c20485630cbe083c6698ce519a2332c10082030382070c0018f49199d000e2bd802f0005029e53f8a671f9202c4545827922aa0cf416682cf0aba158c547861b0c020ab467186f10dea2a1454680a7151104c60778131054a176414e4131864203be07781311ad2054414b829b1a7e34446b74131850a0a2414182871b06350c6888d1881df35c46b38ba1051a0a3c68b8d111ae903160d1801b04da0cdc19d833f080a0314077813102de057c0bc89b309e63baa0bcc5251d32061c10e8ba105ca427a0afc08b15322a4c74c86f1152d05466b38d6905323452098c27923f20a82077c0c5080a068c19f833b066e006c135826d1e3203bc09886f5011504c618f86850dea248c55089b5155e1e74796921481df2a9454c89b904ea0b8c6b88d671d8a47e415340c58346027419f801b04d609b412d81311e321f2c1cc80af031e0c94269885f158e249c4308ab1157a3f843d487b302a21c6420e80ef156a018c062817902bd134e377818fa1ce063a224c2a1226a0a72202c1a3067e09b454786ed15150d1e2ae870885470c446158316853b0a8c6b88d43053a3462151c3471a820a8c68b4347852e0a6468942a59dfa0d1c152829b1a810d1e6ba82971a8d0d0628684fd043a467a192c325124610c448d4325887a10cc557432186020a8463d800922690c0602191550aaa06f2178ce871505068e00d8350814f14dc7b08e9b09ba1014178401d8dde29ea00dc26b04da0d2c18080a700360bdc6868e9b09a60c8427e81a30276407c82484fb09ba3d848348f27036e19cc62486f30aaa157422485d08037029c13690e705fa006c3898ac70dee2b2200dce7b04d609b4722867909f6143c7c685470ede061c8c685d5008a11b400d801d043a08842c98280814f09b43ac80a686430c845348a6b064a29ea053c301069609b40538341068e34c428a82fd0cca1a2468d86e321ba13ec28786c31bf6061c8c6820f0442032450f832d064e2a4228ac26d0a290d1e1a384d30a2b0bdc3264341814e0c041368a77142e29d41a08a6b068e1bd453d43478f2a3b0c17e4341864629a417b86f914f1029e13680a7033729dc37d8a74814f0c0413680a71e120d040cd832f158e0ca637d8ac28337022c54986f51531029e18080a703360bdc190c34706520c8454c434795220cbc552419b84da1932053c0a7068e0bf2053d0391f220d3c1a5904906020b7c135826d05ee1a2468d8c891dee192c09384b90276066c8c6876f030a37ec8228515123e456c7ff86a9077e029c70688470642210a053c0a7100e2154426884b0a3e422c758430184da0c0417b864d069635dc73d830105ee19e43678d8886030d2c3b483010d223a6417e46919eda13f478b430184da1d64180826d0d221dd60c786ef158d0c063b4834b04da0bf47f78ec31a36199485f869106022a823b4c77504da1ddc74c87688eef289437d8a228eeb09b43b48e990d22022c5458abf1d9a1bbc5508ec3158d1a4613687691d321a4437d818e8d2309b41a587691d323b0c3328d6b0df61a423b4c2fd21ce19323acc2fb0c9b19343e68ac08c9b1f3432644d39436134c534464b869609b454586f7151a192c3768a8e8c97343432545278a161b7420a448d8a4e135c24647138dd62b12388c6ef15491c3e3758aa48daf1be455146cb8dd62a3a363ca89152639f451146bfa42a04a43c9469189e62a2233ac4e10d123d6a2bbc04f080e03dc33943598aee00b41ac4673811e032a2b3c57503e239da195c5390a6e187a0cec567065611740ce8e908cdb150435743778b060e7425e85cd09ae0dda334c1b5236a3f9a0afcecb02bd067e26b84bc80af015c0cf46638b0a173a326c6f7157d150e37d85428c971bec544456d945615b451746198b922c7a301c321145917fe6bf86cd1b0517ce64e86cd19310ee61dc85d48b931bec04545b18d821b0c773905a8b5f267c7b889c88b130b8413a854e8adb0c8c1938aca8acb) (ReplayFast.packedGroup 6 0x36fc6de8573072618c43d2875702ed05061ff81411cbe39941c98575087e4144318414182821cd43a9817784d203ce0738d7a809300940258657009236041ff806d847629da025c22d1b3e387470f8e1b0af20504366873b1c421e941ac838b072205dc70b4049804a08b40248d8107fe012c6e08cff1cca0e740d7843e80970ffc2ed804b1b7e339c2b9859704820e743aa87510e921e8c2db86eb0c11012e1ff857902821cec39a87a50ea60e7467e836306b20e2c1c8817719f101266a68041845a03cc11380278112055a012c22d038201240258659045a089c0ff82d31c32367c70e8e1f0c56009c0a085db0af2166c39987390e761b343d187730e1608c471083451a6a160470b804100de0da435c838b176a34ac03680250866107c8c086070d521bac5f042d380960ffc1698e6b1cc2370c073802702821ce43b9870b068a01b472c838b00dd0b4e23e823b0e7e081439a875104ca039c6de81411cbd012611681c105a6367c70e8dcd004e38640a087390ee61c2c1a28e1700de0e2c6428cef0092037403642d387fe08b40e0865905a6118c052892288c7039c06d8cfa85a708b40e0822707fe02941698d931bda37a41b5c0270af2039c7a542d3811201646508f07018d07066af81c1028a0b4a16dc5db06d50b4e16d863b05a50b6e7358dc108fa009c56783bc85a70b4c6e1847d04760fc2169c027077a1ccc102847d1b0107060e0860105a6051423182db1b3d118e1ff80a51246036c2b38ce685a737346f68def0c5a0b4a16dc5a3028a159c70b8cef1c3a387c31485eb08c616040a28e1705b60e2c2e6847302c23dd22b3c3ff0bb2178466d43ff8c7618d473541c18c4a051430082d30382029448d83ff1b3e036c67343ff804e0ef439d823107fe036c70b8e1d1c3e15f42f843ff99f233bc6808cff0afa486a169cdcd1b2637b46f78ce9028206bc1ce41c18382367c6e18ce701b60904052891083831894113802705a607042b8858106c6159c23141c1980e0b242d181cd00ba017c04483ff038216c430282f70ba518162308465217116c606d8a2118220e7c25e86ad0ba507065fb8bf506c60e7c0e042d3828a1764169858106c61784231ce1d0d9a38821b1ccff0d9a340a169c5a3039a05142ec85eb03561cd43a9805d00be301c11382d305b60e2c1b185d30d1a118c2d88137182630440cf446381b6357a16dc1ab0e721c2c01384631abd0b4e2d181cd00ba301c5fb8bf519de340467f87070d9a33dc68182cb05a60b6c1cf86a70ba518066428d4c8bd7034c2d88d5e8bc3036c2d845d9804e395c70b8cf90af2159a2d8c57d0af7009c7a5456781b63d2a07dc03501f601421f5c3ad07d5158e0ae83b30862456403e86a5168d15260ac90928a5f014c21841ad8aea166424a87b70f72081439a81ad000239da291c6550766148a293c05100f20e841d887dc886300d407e8c00884710c4219842288f703cc840847286d711f433f836a873b036c23d43598c4e431204dc6a5073900b601683d501360d6221bc59d1e8110c621b84312231148e0808472886f25e421b89688987130c3cd44eb80ca13aa28ac0351e690bc630a82f08a030cfc27fc26d06a513f62f5910889e724bc035891089d7019c55340b7926202dc4ba44e79bf6083a26ec4e50541043e3448161021d136611388bd01261c02266c26104ba2afa12fc2fb026a1a34266825f20be3cea269c5b318a912d6135904e896303b4001449b9b02091c6ab449398f2035467744579f7608b20fec5b500d207f222ac74d0ec50f0619183c08317145c0c5436b8b361fe2104c1c320c500a6014820881031a34280402b810200aa07cc0f906d5112627b8b70858f12c4163443f804e159a1acc3d506b10d160148344887b15d48e24017801a005a0a2c04102890b0e27f82c28877157435a43c18d7a2c82043c4b5010d0e160d983c086bf0fd4129845686bb14dc34b838484eb0d741af8274884b019462740b58c0a02d2208c42b2395101634586870a910fb65bc8ac3037e2c4a1ccc5cb1d6d0e2672e8dbd03b237a21c1c5cb09c23ada16dc2db067712f475392248643148c11583ef07da1154754431d809e19ca182c2391a990bfe2ce907901050bc629386e085db33bc7778df885d7139c67742e59a9235840f28c4c816b02d412c40ed81da3532167c227050a08a2157c35f055d0b368c989e285730e7c18e42b19bd618dc6f642ada0ce2c7a100c39304010a9e0e98dbc854b0e0431142a18d12043e08785e0853b0bb47fc429b882211ba14cc2fb21e6347c1ab42978b621b92147c6ef175109fe3778b72835306a42ee827e84eb1054005413985f63c82059c139177a02cc3778bb6827302cc5db8139170a3b0c14b413984ea29441478bbb027227dc87988c1117e0ccc5be833d16ce3b3459b413984ea29441478bbb0d121af417f88c1117e2cdc766831b16ce0cf417b91b30dc61b0409c85a51de614048a3827315ee05b41938f47225d0a5e37c8bba84eb3c1c5b3833f1e122e1459b8665063609d42978af6851f02cc37c8bb6816702cc528903b052d02ce14780b3026e3a645dd86f71e162ee2059c0b317723a6437b8bba816702cc5d99195052f2ef43758296816702cc78f8ba2816702cc0948533099e019c212837d0f0e3a645dd869d09d50a5e74c8bba851f))))) (q (q (q (ReplayFast.packedGroup 6 0x135c294828c840b0d646f782391a0107d6000858522b600d40c041f3990a301c0e6833500be024c20a41db83e6321c0ed8c6483e707cc0fa41f79be2379c2408d2683eb377465e81dd1235079e6148c9907aa324a0e0ceab08e607044bc896f132210ac6608e5f07aa394a0e0c1c103c330a40728020838303846638cc505b632e20d5c1ab1852035c61e402d81c200b20d6d21f05f106ae06d80e1196105c60b8812482ef439c78f807c828b2c5437c8b0e828301e403e84e5168d045608a85f303ee39a208ac5f30d9a07dc73240fd8196325c0ef8c64819707dc0ee8dea813747f4870409793221be44cb406f80da13ac03386ef155501b64d986ef1371013661e81f719f9012606d8c508083010464b81f31c7901060fb81f5190d00d60008031807e44d42ff402f86ae13141a94029942e244453a8a71217a29ca012c1e1046a08cc68040019abe08b405680251a860ffc0008227045a07ac0f381d3005200bc6748deb1bba37b48508de7006219646f480df079e02944bc403181fa10c41d9805500fa439c0ac846b22621052017c227045a00041ff802903ce07ac01a80531832195c7338cfd09aa308471e802f1cba0fd406f80a500f23a2c4c1402f80a600d407e85268053079c0f58035011203c40278075052a321486d91971c7a0b147b74025800200946e181e919350096000801f004e168c6428bef07fe08b40128659005e300c6e08dbd18b6339c0f980291b5e36ec163858300de026c2e7402f990a07a40f38c3d192a321c12080df07ea305464886d90a9a01b41334027804e316c0fb8dbe804f07ac0f48c96804b000400f8bef07fe009401780271806370462d8ce703ee07cc06d82411b7e36bc2d182c7243230546dc86d904ce1d443d1854d07e61b3415c8dc50d4a32aa017c0250002007c1ff8227036a195c2d180271b82316c67381f301b609046d78c151b721b6413387510f4615341f986cd001637142c086a9052e174c23284610c19009e00081e918a100960008041003f3c940f481d318c900066af822d015a350c6c08027004a08b4052801f07fe04540008e5f1bda33fc2cd80df040d00061ac85db005e00c485081770f76025c000814104ca1d543a887410f46430430583f519d100c62ed80310092379c1af8cf8805f15e41ac8de919f601343dd81ab012e394c01790a10195045600f822d0cb20ffc11381151cbe33fc06f8922822b06d404481c3006a0454491814181be336a08ac05319f609043dd8097005e34dc02ccecb00e9007e6c0804f045a00d411381b503863a3c078865907fe007c02c90a1028204547328ded035a0e2c7c486e91f61050611d8d4c822b15e485080f10f76025c000802f0196012e0258afa819739746f48d370e861ae434f8e6280b335fc01880491bce394c11d804b9eba01da024c1ab079e0b4c6f4401f809e08b4078865903860ffc1138089190a032c7ae83f314ee08fc00f81150afa06ac024873b1cbe39943d2838d0c61007e1168227011203c48cb8f5d006a06d4027801f06ae01640258e4a822b012c72940498af2176c0d587330e761e8c11887a500920f3c72e85970e061bac3034025804a314202cc059036a0b2c162811503a238348084077926e10cc587404b864a248c2668a76804f08b40568026806301243e087c3040a1cdc0d580971bce000411d90c0804f0ffc012822d006239ac6e18c9b0af200d407e80271a02012c32b8e6700ee37bc24e873f0e6a098a03bc0530f1639640d5873b0e6a1e943a9873d047a394403b838b0b72152c2ca86a103a20b14720404b828a14bc72c8def035608e43dd4027845a00940188c9b01fa089c01a8dc307fe009c6f7804b03820e2c1d983a91cce39641a2849480970094018804b193500c6012822d006203f462840318062350a036c76d0ead00c61ff8025045a00c4036865702820d643dd826286b308ec1208ce884c706ac6288d7907523ec473d847282ef165c2cd8dea8283089c116806d1afe02240da8579028206ac04b802f14ee090461e8cf9199a014c1d4835b1c1a3ec20a0c5db0e661cec3d187a514ee090467e85970c621c0c1c586eb08da0fcc303406d828a05040bb806c835f430c56781aa82ef08ec0a287bb035635e2036cde700da33a20a0c1450a5e324c61e806d835609043dd4031804a08b411381b5028200c464c806d02ee37b411d804f045a02ac04481b522ba0dc400f809d209105de6128227045a02248cb852f1cca15d40bb852502fe11cc69c838b075200bc3189051077901b60128c990097013c11684310cad00c6012804b044e0ffc11680270af202ac0d7852502fe11cc1c5803100da37ac1318631068b41440d54031828a0ecc0188c65077a0b4e11d87ba835f089c1ff822d004e02ac0d7806d04c7379c63283a906e63e220d7c227036a08b40a0808903561cd43a981af181a31940bb915c8383013c03bc78500ed009e013822c82ef05bc82784d8828311745f6404b87fe00941168657009605dc0a2817f00620ef439a8753035e05020bbc22d028a02ac1138089036a05dc6498de722ba0ecc027823b1f120dc4765904682ef06ac39a875302ee06be11d826282ef08b40a0cc65076617b2025cc850cad00968098024809315e490d4025804a012c1ff8049028239ac730836b1b8505061ff81411b82) (q (ReplayFast.packedGroup 6 0x992133c001002a011c03085e90d123b0c45e90bf041e024c1ab800705f644d490e91e70bba06f43578e390aa212a47f8419582fa0652132c937132225e448588f912c6108c28f87be847705f48228e03045e37a2030c047002a0004030822d04520224026823f042f08d411d809706ae06041a9833d06720bf485f8159020507a619c90be80c302940f48089009a0994292803f036214e410b8f1f1eea05dc1a98f5d094e12a425686dd067a43742368407080214440be806106e23a3a132c0a504c907a611385e903d2149488d88bc83d3029429c835704ca18ec320804d1846370472f8563193207a43264265846a025c11dc25d0289081e4b682fc808f0054000804703eb08b40edc4290b7902de114822d0112013411f809a808f005400080b7008d03ce31d86411cbd02de05b842904cd02de1138e9d014a16740268e990eea436412e80fc808f005402380008113161404140478852099c1138e9d014a1674023804d02ee009c3898ac6809b18ec31f8e64808f026c15582610359005600a80ad006b00d411640339a220602010c93b0dde24d200ac021000200cc11682290362011c30a861300163a6476182990c4242fc0068007039a013403d81ab0206005484b404da26a19d200ac6150c92172c00a8eab040e076c09b8919123a374448d40158c2a002c0d885c5052e184c77986a903ea3bc400a820b057d011e0008033045217a41168021016e197411d804d0896188c27080f3008e022211dc5e908a609942de404d8cba3a64312846b20fe0d5c17b82fb21ba01f40d5804d2171063e47e86ef11ed04be1c78292816f00cc11680210b8a16f2044c4e10b1a00e4079404d8196013463290fd192d00ce01080010066184474c8ec3117a02940448285212d02268b98674806700040108031006619742e2818f044e17a40528089036a428c82782771df61b241ab83530d5219a2019c227051a112c11d8089025e13841c586490bd2029434d86252146188c15485510aba377c798867d08fe14a41a99025016e1ae460290d500663072146c649014a3a6423d835705f601f40138049217108ce29d83d881e744d479840e79ee63a5a05bcb6d071e13546018c23183e2fd460585790a0d00860008021016e02b411486110a560d4c19c84e6816f008400080b70a5646f4114823b0bd2116c31182ab031e117c1548233035902de05680218002008405b8357017e02941148181217e188408191ff02b2405a05bc001004203cc0738229047e0a342c285910b1e197484b83fb05520d5c30a90550a02060417e815903562b6c6648d03016e2412154cf23209e42fa146c615001618440d88f151d82188400381bc81cf03cc000802104ce163c2c282170c2a0d5c1a990550a020c7c5b682fd019a05f4873910701ce00a2133c03f037907d630a800b0c26184478a8669052d036e0668f87217d0086079800101b6008432e8453014a08a42de85e904c9036e07980db0001039e6be81df1a99036e073865d03ea036c114823f035a0aac1ab835316da08ce1198cda847f14d42928f75094e41bc0c3850f0525036e10b80db02ee0aac864817c81b700fc0d880db0a6a14947ba844f094e12a4256835706a6002c5b680611d1e0614748826522b5036e10b81ad055608fc06d8cda83eb101c7918f07209e42fc1ab8229007e415c027805b112a3c1c235920909c60bf2073c59d0c9207d478f81ad0556039c11e90d102fa085c1198cb101ca33ea0bec17d19da08bc67440e78c920a1411480e1217e023c827915d01cd09962a886228467035c11c8cb882fb08cc0be423f987a08cc63940e7992a039461440e181ce038466041f58b3a16142e940f38002089c11685e9011207d407988f1117907d62f485350a4a3dd4253900106a604bc1c788bc81e7089c11680a506ae03cc32e823f209e0aac791835316da07d2079c227045a02940d6835704ca08fc07985290cf108fe044862081e71604324859d0bd202940da904f02ea03cc13b856f0d92198411f831484cb089c11680a5035a0224132817f06a646d4155829104ba0aa2132c227045a02243108649044e08b42f480a5035a0d5c0da904f01e6099413b85c1034a0bf2079c64901e640940ac8c5084cb06b403e826381e6314211fc33505f908f62318c9501be30f2024c04919b508ee2f485a50c4507d61828cda800300046af41c1978e284c1aa8be282e32f1437c8bbe804316148ad82850301000601080010bba02b46d3411597aa1bbc5ee40fd93321bbc4c840f792721be449a40358bba369a010c001006a07d4010803901ee439c07e90331cf6045403d40fd82ee03de01c865707fe05c42de83570aa216442c780fd030243dc17b82fb1ebe42c403d81d10d5e12dc34483b701ee081486c41718072195c1ff8357056a03f417d85dd00ea43dc08acf5f030103f604d91b30302056417e402183ea00d400080210cae08a41ff85bd0aa6163c0818353011e083c19c917f022a1dd2010c1f50cae00d4000802121ce14940c08e7b030e010c0b8402187fe03f411d82f70bba38e41dd80210382073c86d8412847701043588abf1a221bbc8888fa9158d03f604d8097236606ac86d80fd046b1f3455f41c180420fcc0e042318b563f32016c6b90d5d0086755842d08da39747298cc11cbe00841c8802c840f) (ReplayFast.packedGroup 6 0x8fc0b082f70d1a32347a7877518062fb40f68c1a847f017400981b3051a026c10bc6951da625b43b583a5075e0a4a0b1c00100ee03fc146846f0a6e11cc02581b3013e02ac0ab829b04ea14140b1816122a61a348944077851a012c04c80a500ed026613182b9190a05fc04c4077851a012c03b90c9042e31d486e817f01320bdc0f78774842f0a340258077013605fe2d28c7521ba073419e869500be1b8c28585e5212101de0bf80010096027c055821302ae01dc5f58053217642c4100cf2904bd01de000828d00ee05a468d834b033b07bc0014169a1b203ec3ba4077981e301c02f91b321b21dd407e827700ee085c03284e122163ca40b4417f8386012c0b1c1b30002027c055817f17d6014c85d807909c63b2c17a813f02c505fe146800100ff026c11a91b304ca301c03f40fb84aa01fe1a581ee80ef104c2168e031cc2093467d404b851a00041a280a50156084c1b5804b00ee0584239846f07660ea41828351051a000417b82fb01f611247ac8f351e9e003c12486890d0e1a8c13e90f71ebe0a448ea8ad280ef0004052828d04c60ae4195807700c2000a03bc6a50d5a0bec07d84491eb201fc03e406185a618e46e08ded03aa38fa025c36b0002084c05580a5068a0a34001804b02c211cc23783b3060a078c17d80fb08923cd47a782490d124362025c36b0002084c055809f014a0d14146804b02fe018418a824880c32bec03b8389214201820bfc32b042602ac04f80a506960c14169859d00ee080479a915d00ae3b9419f817f033a186a100c201047e07546a6407780ee2bea025c001042602941a2828d06be0d2c169824b00950b4e3598e3a85070a0c31c82d28133167430f861b0852179c3e8809886d700041b9800286bf346c12390d886b30bec1a84345851a00041ac835f06d203fc1a2852304260dac07c82f904910dae16d800286bf02941ac8263051a0ae4041842922d645940008213013e02ac1af836b051a0dcc3264283850632521b9cd4d18a2075c6a143718dee475c4c943698dee1bec588435f80020a3415c85d504c6020c17f842906d20d7c001436985720a3413180830b061bdc0308afc85f30d2c17c4359851a00041b4814501fe026c11a8345013e084c291835905e2123c1a5824886d30a340008145014a0da41a2c21306890da61468001028a026c11a916522d6175404f80ab04260d642ce808305fe32ac2c1837f07f60d7c1b4836b809e3cd48ae8e8f02c90da62ea82f107720d2c25584e320721b8c20484fb0a1e1dba1b1cf4501150d7e1bf82cb069e0924207834b067a1b7c27c850d05e206141da835b82a63d3a1acc24703ea0d2c19f915d05e10d1604f80ab060a193412480ed062b013c03a8f6f22b90c161a581e300050be61788002846708cc63e42f185e2328c6ee42f185e2075c3d38dae85e3316c0ea8c8685b70b3c31482d39b8237b40eb8c98859f37bc6e181d719350ae615c8e5f0c6e397215cc6390c7a3992131c2631cc218a472f42638c6618e473541e384c6078c71e81d51b7d0a166d781d71bb90a0e6de81d71bd109467358ded04a2393a0f5c1eb1bd1095615c8e6719fa09547264267894a13cc47541e7844e395c11381e684930924133420185063772011c0ed0056008c72e8dbd050a37a2015ccb119d233f41548ce6804703b416982cf005632dc6c98c5b01b2008c100402b850a37b40158cb8850b0aa42cc828518510ad615a8d4c85a739946df802b19850b3e2b985751b8107666a18d4d03b235f2165cbf917ea091460542c78b320a12124c24919d2090c6764249849e09246e4426799ee37941228dfe847f36746c9824519cd078e0f1826283df07bc6df8c5b03f236ba0f7c23f03da07bc64b423f9c7a07c464341e383c607646d741e5847e32e2023c26703ca011c6f642bf89f60f32129c2271cbe094c66241e787a233120f2c26703ce079473283d519850ae615c81f1193630f412a8c908573370c67382551b710166027803700b10ad66598d43055316642ba85b720a242b214cd1e909fa3ea2149c6790b250a361368000850b15d40f890df087d09de6398c9b049a30f20cfc477033d099e72a8c9303ca379a125c49b1a99091e123824b1bde090c70442479bfe39441238de4839f073c0e5869305e10996257853922861b9c255915284c737ac6c981ef1bb9092e128824b1b91094e1e88e56847f331c1298cb0844f460c1e983cf197d07d60fa8def1b92093467442179cc2380c126824719f632146f441f583ea13b41238d0083eb38241298cec83d739841298cfa83c3075c63c4195892632ea000c0011abd037606e8cee81e731cc1178c64816f17a474a83cb041d01866bf8d79079e35ea026c00d000e01ea023c3d5197100fe3388eb2802f03840f04015802a074c0ef8dbe802b364c0f58dea8003000400a803f015a08a42f4822d008e07d4761820f0126005c2fc915a808f011c056823f0451011e02380ad045a08a410b804d01e616742c28e9508821732023c0ad016d00fe0308e9900c2011c01f90231d8602942de82290aa616442c783330302083c87b9016807f000400a804700c2099c114822704ca03cc01f826306ae0bdc17d913521ba177487b819484cb00fc34481610981098e761803f0d1241141ab82fb226a3cd416785dd0d5e0eec2568ee104c6))) (q (ReplayFast.packedGroup 6 0x1447a18140810f137c0ef81dd192d020e0ea81d31c2101fe00f81e11b3d01de1b4814480c34874310404b80721a24879813f0179011e6a18d4d03aa35c2019c0610ee900c607d809a803b007453a402389c20efc76482a4800301dc019802300620a34000804b045601fc2d290dd0132073419582f70d1a017c02e808309c209ac023408382d2062425e408180ba167a025c07700620a3402591eb00ff000414680770046026401980310102021c6428c0f180e0174346826b00fe0e9c1cf84f70a0a0fbc14d407f88e20e1c239407780ee00cc018828d000201fc0b8803100ee0a340ed807f8046020401880770b0a16f2023c04708e501de018822b0066008c146800100ee01fc76186890c4209ac04190f3243a085a041cec304d6188485f80930d12167474a8083042e0ecc68e4083881e0dfc68e8283000501fe03b8031045600cc011828d0002187c74e80610d1616748a881e301da0ae41a582f7020215dc0c08fef02a611244c6807c80ef0004001802304c60204019803100020b6c29183b30202023c1ac807c80c31bb419440598d861b046d54033804600c4146803300b201fc07d808121ba0cf434a81a080b300cc018822b051a008c07d804b805a0312019c00104d60a34011800101f600cc1b4821100b2022415c804b208a3c6479140598422020412381f50b0a0cfc71b81bc80670a3401180fb00620004115864d006601640f180ed057206040f5803702b211cc0288f3d0762081a02cc0330456175404182ff06fe160c02c818100c2369c1b98523123e103a030c4f920de024a02cc06122b20bc2019c0770101008e011826b000100b62d290dd01f20732011c02300620164092802d018a3b0c0c090dd0602344417b833d021900b6000803100b200b4146803100b2008c09285dd03da094c23781610a6e00cc17b82fb0892454a019c03302d3124435841258062016401181b3051a026c092852b23b203142d290dd039a3b4c00785910b1e06048e183fb09b63d7a092c28d0062026c01180c50b4a43740bf81cd0d2a11bc2398005001e01740c0912105ea41ac09240c58a7212bc15f80c480ff168c3314059804600c4115805900fe3b0c0e291b30b4a132203fc02300020a3402c877502d20bdc346807f03ce07bc79d81e483cf0a3434680310b46303c002805f00ba03046d385090a060dda03fc059051a0004011816905ee1dd403f81ec82d342ec86e8c0721b605a203fc07f03de43442d3826f03cb1adc09fc4e100f901fe018822b051a168c1fe818106a2303c0068c070b460a3401881f3066a11bc10782530aa61ae476f83ab1e090166000828d004600c411580590a72070403f8f6b0b4a05fc0e68403000a07ac09f8472838343248d990ba81f300343ca862080b30a3404d40478a5617748e14023808e008c018828d0002016407c81718d12060468881710696068615f86e282e31c1435884e1086d03e6011828d00b200c40ed4059808e00c40e08001051a008c108824b21b1011e000826b0062008c000802d051a00c4011809b0342022411a8171028a060400082110bba00c4146800104a6011c239846f01f20ec4165834f04921b7c19e835a805b0d0406040238062008c11581eb00b1008e000826b006208ac02c8001051a079c34d85e9005a3b0c3448093217e18840f2830521e61b8c90e802283cb167430e822703ca3472113c689042f000c6fd82f109f636ca016c5e9068e426c3ba868b0b3a078c076830522a20bdc90e81811cf2083c793906e804744440118161005a38e20f3c031045601640f381eb8a562f6c6fd862083cf000414680310456016404d823503d605140b881e70302085c48f8d4d1aee093c66d4217851a0dcc11a41e783c60bc429190a103ce0b4a0f5c34b060a0ce404782f10baa0bfc04990bf03cb148c1d1840e80b300c40d0805903830afc7d44059800209ac01881a1051a43643ba80591e32023c1ac81c105ee2f6c045901905a907060f182f100fa0ecc1f5408f84d60d2c18282f10302369c24587d880b30a34018822b03421dd4000826b01fa43640da81e5011e01641ac835105ee0604045891f037e070416786d91bc90166135834b060a0bc40c08523038601620f2c28d006206843ba800104d603f486c81e503d6094410b82f706c5085e3ba81e305e2148c850822703db2efc3778bc683d70d2c18282f10a4607ac06c8cda83430a3404d8235028a46cc1b1404b80960ac20b1ca110df2282a0abc6fb0dda283a07dc6f717ce1bb45f24031815a00c2040c0fb010103fe8ea8b4a810f30943148c26810339943148e6680ef098c8ac82da8097342c31b8e07048a33fa018c031051a012c04385a5000201dc07f846f0a6e11cc1bf90dd039a02ac02e813f02c21a340408f0f1e0904fe2d281cd00ba004c86e828d219206cc10b85a5039a017400790dd068e10a490085cf03de0bd416082c90ed619ec3e781a081f718bc31b8e6a810f058c000807701fe0a34237853708e6012c0d9809f0156055c14d827509f2141428580c5010e03ec0b09153027e1a3419d40fb81f60da2043c1b317d642ec86883b1010e0d72062d1b3018903ee90080fb0b46303c60383af1956017419d82c905a20b640d04163851a012c0b185a50002432403b80ff08de14dc239837f036643740e6801300ba) (q (ReplayFast.packedGroup 6 0x400385df0132000400380230032185c03c8001000e006402584070b16086404d805700ab29e453b86fd14e901362ef858b0bf5012e2ef859d22f218742038e8d164d00660118001000e177c761805521e6013404283e107ce031c30e84710aa21584270858d009600643108224818f0f9c2038e8d00fa021c07c8c76810b043c000404d804601548798ec30002001c2ef8085088e0f9c22c861d0aa2031c11290bf0c42013408140c7800203061f385bc810b000400385df010a02665d3861c810b008c02a90f30d12000400385df080e11342fd8169014a42a40078102810704dc496892b11d61e4449440558002001c2ef857f0b3a18742038055090901be76689ea8057058407e4023800201bc2c584b30002001c011802b02f2032a037c02b0046001c000817900dd01ee03d86410c7a386a03dce190c7e3972037c0150065015674685fa807701f479a84e100760eda015c023000200ac10f8114805700040bc80068017002c0a080d8804700042fb80070c8a190c323802b004601540378139021201ec1b3810906a6431c02782c3000242fc25a830d061e034420581090832077424b834280df00040038647004600ac2fa86450c860d9c02b90b901c201bc03dc49f044901be02790bf209e031a02bc0150966021a02ac001000e191c0118643011e005410c849f010d008e0158001000e190c32386250446086c00a808f0d36008c06980f1003a0154079806f045e364c02b8dea80df367470280578aea15ea02acdcd1b3e386c1638c788047000400386430c8e088c00a807b0bee077c047802b010a086c32285df217200741ab82fb00aa1454011806f01e501563228647182630446e68e191bf2090c20f8433085e385442a8ab3154e015c202840b194d00ae00085f5000e191432186470056088c10c81bd00720a2404380f9217100ae00080070c8a190c3238625002a023c34d80830056026402a80c104d200743aa82390e6e364c21e8dea8133005401580d70015020e00380010c86191c00a821b0136007203dc85f0dde214a02accbb1972020c661400b80aa32c2003c001021a002c7448ea1000d01e63268cad0029001e0718099021a000403c8219000e06ac00a8a76800f038c04c827500f2043400085e300163a2410c81b500ee3ea42e1820f03360034003801f02ce01ea03cc10d0002002c07182190bea01e414c80df0386193c00a88550df2217203cc001021a178c0058e89036a038c2fa82752106083c003800d1e2a1b8477986c1067e17dc10c821b236601e400a819507020dd4072820502f901e613a864f1baa17040838079003e03e400d40df8bc606d478a8dcb1d41036667780d91c31035e06b80c080ab32ec06f8cc08017043400080550016086408ac1d900650156000810d04320152076c00d1fe903966e68d9f1c3e33bc0d78e16818300546e68d9f0552386a004c009191102260768d5e80ab002c07180150c4a0434000808f0d36086c15a8d7c801f00dc2a48f691ebe003c02a819f0a06319a041d0ab1961006600c921d1df64542005c10d00160864000407f8dda2d3a005c001021a074409f80e304360784018807f00160f841ab82fb0d5212348548b690181002e03f8001021a074409f80e3043607840da857f0016076a03fc001021a074409f80e30436078401981d3006201fc1d9812480ff00cc018817f00fe03f4072808301120574354803700760644886811483c30004086813f0afe452a005c55f001646dc2e8414181ca035c67d413f821a06d400085e30c9e070c2bf8651027e05042df856f1df60d5c354821b06a6041c750830f0616199a09fc1d10002194409f814083bf2ac43778aac810737340418d9e8283050404741dd820e0604027909283b7041c736804f1ecd074e65d8cb903a632da0e8c1d101c6007c01941d181c6007c000810d0c9e086c07081092171038e0008215021903860e880e31c32038464a40e381c6039463c41d19976038461441ab83560742065c033010f021c0658dcc83ab026c03b41d19c3e18bc70d41ab8c6a18fc73340cb810e032a04bc371012d032e0658c64821b04340d0c0010b16088c2de4017802e31e465d80e31c31065678a82308313138416b417f82fe18cc3208e1e82ff386431a8e6082c31bec0b04145a1b21bb437d8b12821b04340a2817f1d1246cc68d833f049605f20bfc10d049600720beca6b14d2285c7668a6682e32a4c5118a9f1d9a2a220b4c587229905161258d2e821b050413581d9028a0434023834b05f6091c68d837300fa0ecc86c8d7b0c6636020a2c1d9028a0434000857f22ca3e6c656916b0062463c8418ebd05f213ec285915921c505864ca86ed132105161108000821b04340a0c2951a8504fe2e5812582ce01f2086c0010ca20762044c015003e43546088dcd1b3e0224041407f9c320a9c6f44015802a37348478e1a803f01fc00f8dcc80bf017c603402d805a3a248d981c4804b009417640418082386c70881f918f1009e0138d9f18f207c470d40dd847a037463c408181aa314202fc5a3181e017c04041019e7609bc0e840fb813a23fa07cc1ab032903b606b8cda81bb037470c40498092357a06accb301aa336a062c23907e2127204dc17d16f5026610282ea811f433c37c808e8037006c490408f8dd62b0a044c6a50d5a) (ReplayFast.packedGroup 6 0x1ee1bf807b1f1d020637c907080f7138479b40798d0a0cbc2744077a2a6072c23b805480c33aac22b405d8dde2e7a02cc51b0735015e0788514807f1a1c01f40558d1610ea029c32f0169013e10f8340809b436c0e4813b1ef9012e3778b5e80831be4564403b949e108452a40398df61bbc5ce402f80763b22016cef300b222aa014c12d0985009e4b886f712dd0096337866b140d008e1e183d6804323ec37b88f8803f008400f86ed1429008600f8a1080230044530401f8dee1bac509401993361bb44cb401394c21bb453240118dd6298a006c51d001900160b780050026060a002c16f030603b40028011009e039a00bc783026d003628f80b2800f001c032806913e9001e4b8806b11f500060038019003e003486885a92176000486480f5002e194c78380cd232e02442064017800e003400c801f01ea005c0e08030803f006413681a1000e00346428c7521b646cc00f80308033001c017800c802b145c208400d801a001c00c80150382005c00dc26d00610066003800d21a2169485d8015000246cc00b82ab011e06b4012825d0436022465d4017a1a2169c0298c0f21760bdc08081e4801b000400a800d002e09b40204017801a0064000801b002e03e406e821b0446193c01280271a5d005e0008015003200340108007002e03da010c2ab009606b200dc00d0032001c03b8031002f00b4012400d801a09b4006801904ea005400380010442085410f801b04ca3ea41a580170339006e0a2802b01aa09da006c01904ea005400381b30002006c00682651baa0c7c01080f90046086c0128039067e1d3c0e784d70051008600c801b000e000400a800d036609d46ea865b082e00e4879802d0e9e009427084d7122224ac49a88eb04ce04dc28e8c5c801b003407c80dd0436193c01280230039003613a81b32172008401285e30432439401385a30afe303c60390cd08f20e5c006805d0676083c35381a48037006413a8015000e000400d802d1f52009400b819b0356008c49b401b828a012c0154019802a001c0d980010b4a43740e680130032006c3238041812e0884040401b9f160134020864501ba006c013858b1d69010604b80230c99006600385a5039a004c86e80010bbe06cc02086470032119a020c00721ba005400080550c86191406e803905ee010485c4055800e16940e6801321ba00042ef81b30c3a006630d8019050101362ef861b035a191406e404b81f2086c012402381f2088c013401f85ee07bc0194015814a005200cc2f702d1005e0d985a30afe170c2e84015802a09c4003801704060b141a940179e4200561358015000e005c8d98202802f0d5c003803105ee080a00ac0070002169400a86470c8a4344082401584d6001c00085df06a6169439290dc8017275437789ce800f000400b85f50046001c00b861500160004322801f019a31bc15986130bbe3bcc78a90348017001c00080170c86191c00c80150046002c10d801f0c2a1914312809b122229d453884271c3233ec72e80c51bd1006600082230017007c0118007002e1854000864700960134112831d0002001c00b8647009a190c00a864500160062026c01f002e008c00080070c8a0acc30a81b10b160a5c0268001000e005c011801f0c8e191400581b10566162c14b85df1e2a184c7698ec10432026c02a404b803e005c0118001000e191415986150c86191c2ef80e1010e012c11287e70032036c2fa8f148033008c0038017003e185448e89210002191432186470c4a17dc85a80188097000400380170c8a007c01182b30c2a06c42c582970096013619f80cc8097000400380170c8e190c043864501c2007c48882190135007e0118007002e00043218647003e012c111821b01e2005404d834f06a6415419c817c8097007c00b80230002001c3228647050e01e200fc0a5003d00e617b9124803f000400380170c8e191408440199c3233ec72e90fd1bd1005e00b80070002087c00c864d1f16076200cc001002e006401180070bbe00e4026801f0696012a00fc001043e007a026c21f0bf6137459387d300fa12c201cc001002e006410f8023000e043c01c830500971a2437180478a1e463201cc59d0e961104233401f808e000a00cc26b002f01340568001000e006400b804b010a008c11283570072007a025cf8b00f6005411a40399d860bec030401f803e038463b4017810a013400c8023000e00042c5822304320d5c00b8f8b00f6015c11a4017a2b61a2476182fb05ee06f42ee8039031a005c09b80830136012c71b867d0d8240d2042c04d0032008c00381a1015201e6112835303d2041a02ac92d125603ec7668928809b006400080070bbe01347c5807b0bf608d42c58014809b0064011800700021a247618055009a0f24879807b002a29dc55f89b515422abc49183250996062c70c8de9144a08ec11b8239067e40d427e8d0480ab008c76180190002001c2ef804d00aa43cc03d8015136a2a842fd82a102d2135c17b8ab915161e4404540559d8616743a580b70ab1012e88681f7045e380469484811c1500660118001000e0064042807906a60f7c1f283e700960cfc7918099002a089402a80c1012e08d41308c10818314e436e812e813308640ea40858002001c00c804b010a00543264085800e00042ef8079088e18742a880c080f3)))) (q (q (ReplayFast.packedGroup 6 0x131c243404397b22d3c3c187970dfe1ed4031806b0212040c8d58bae808327644fc8a03141e27044e7812d0f8e19bc35d875f0ec2055c2dd87db141616842448079097e402c1b08399140100ee00e801702ea39b401d808f222e13d4854811704d602948a782df05fa050c0518073023605540ac815b02061a6405d92210556023435d86eb16ee2f045d683f7179d00ee85481751cda02941358ea5017e39e417e8555014606f405b4017803a0b7c03d85130a5214ac00b831f06720cd41a5803b05f6010406780cb025201b40578043230e2b4a021c1290f8e2b843af89491b1604da020c09b008202540ff8043030100ee00b834b066a0ce403d8529003a02640c080ab013e488433c82ab011e000436781ad0da209740588e2519e20de486d915d1b4a374c0eb8c80802f01ec2948513003a0b7c793906904e607fc01d8ec305ee0bec0208017019f2a4c55b8feb1511005e00b80cb945a297c51f8a57146a031e78887670f05005e094806d015e1a1419882bb0ebe16ec0598ae1002e2522059cad30f062c1a057cbd9169e19bc7c0406d963e3b1c5b7404193b226cc47b89c11346283c34281bf065a0af412e80b108aa095a01dc06d00760d4c02082fc80f7007416f807b063e0ce419a834b17b640948378dfb022e0254055809905f6026c0578a2314ea2a4c4908ac3151204a47e78feb0d761cac3988ab700661c7c3f08f0d028e01e4553806301962aca057c2df0136112408b80af145a242452f8a3f146a019412e812b0f8e06fc00087650ec61c8c3a38f9903f612fc0dc80c71a4902be16f809b022e04a405986bb01a621c449a8adf15a62be40328685053a3b1c28f871b0e3a1c8458380cf0fae1dfc38b811d032e064c36d80010da203ac05784ef0bfa2c04104841707b5034e16f809b08920004069806504ba02c466a915d1899034e36986d10d7604a416f894912aa00ac4bb86850f8e06fc3af87650ec21dfc2dd872f0fb61e0c36d8079026e17f44c084d70a6e454c29081bd01a609040cc84ef07b60f7420b83610cb61aa487b40d39a4a3642059cb13132a2d3c032825d016203a438a829c813726cc47b89c11346283c4ec89f9016204b43e3851f00021b440ab875f0eca1d8c505877f0e5e1d340cc805309de28041ed83dd02920d841c14099811e29bc910811705be0aac04682fd200a056c33c800105561b3c0d686eb04ba2ddc6048c17037e025e8a98dd2811b283c5bc8be5200a1a0c15e8bd917f61d7a03dc07b0f2a0bdc01d4087a43a4572042c1cb039215743e24051818e071c5ff80510faa01d203dc175204a41bc7ca821306a5010e8ef80430449007600e8eff027612e40938337209a412c783817505be1464784807b0546413c25a826d0006084c339905d09f213ec0db8347081a105c876802a81033c1c88082fc80f700747849101011a413a00ec01d05ee0cd4036c795007713fc018402f8a2e0212014c05b06a5007616f80291d8601b400e802f2152445c08b852900021bbc367901504fd00be28c82df005e04a45ed86ef010e2a640428b6a805f1bbc521401d80da132c01482fb1d8605d416f801d04d6029473690a9222e080c08b84f50a523d7c80d80010dde1bec3678353063e00bc04b8099145229643c187970dfe3e64031806b128e293a017c14b1e561c6c55e8b4901662c345ee80cf0eba005462c85c70ff60a3c5e680af0d0201ea00ec06d099600a476186ef005e42e400e8a2909462f6c558402f80523b0c03686ef0a3200bc04b8081121e09b41e285f71f82069c01d402f8dde0bec761851917b600bc7f580d301a200ac09b826d08ee026a069caff06aa24ea04dcec3037e0344015897d026e005426b852920ea048c4b9836d0b9606f40638b751a9101b601482fb1d8601b437789de80db00a417d8ec300da023613691ce80db00a417d8ec3011a02948549117040613d427d85291ebe406c069806d05f63d7c08b844917b63b0c0ba82df00021bbc36786d101360d4c4ff89c714121dc418f81bf0f1e1d743fd82b70d0209cc145831901aa1aa43558d110d72071c25e8cb51b2a424c1d083d102e503566fb82191b350236036808d01a71bbc4d4408d8dde063c4e380b11e72097486d8cd4805329bc0144085886643b2040ca5306aa243a014c02904da172401480850dde1be44d389c501022852042c26d06960104018405b83020234812404182ea1b147528d0f062e046c10981808053010417e91170a5213dc27a90a9014a453c0ba8e6d014601cc0aa815902b6046c8ef81090206082c06986991d9602ec02d84bd0d02021437c86ef176229945ef8bc900522f4a069cea5017e441423491150175010637782fd200a034c478804081a719e447880010d9e0aac0d6825d1ac903462658fd11d022d6a065c5cb1ff5031e85d8be881030cb40af40138a520ce47528f85220a0474040401180221bdc00940c596622a345a885b3166502de112822d041a17ea05acaed1716128c5ae40a985d209740df81fc813714f40058ec30aad026637786f914763b0c51c40978df61bbc53140918df2216a044c6f91d59021e377895880bb14f480e805c810b1be43778b7e810747dc081408189561a3c386402f8256253c04091d50a7a046403282e718ba0d548078417084e2cfc59a8b4309c2172c746837f005d) (q (ReplayFast.packedGroup 6 0x9b400b82df004a025c05482fd20aa010c3758023121a02d451c4023804602dc18d89d300f22b5a011c1ad12f614948008f7f1cf6261401189708087010c4878a3b016b0c6c05b404382da02d405b831b008502de0008525200205dc0668048816b06b44be852520023dfc73d898712e6008e011813681530bd4873807300020c6c58f8b4d146a481c04cc4a101621112039c0731325025e16f853d0df21bbc0008353063614fc59e8a3916aa0cf45918ad7152a12640c5403b82420dbc05b4035806a050c17e800504da005c16f905500ba02047bf8e7b00761bac4b38a4d0c1e00f45774035800a005c01a852520023dfc873845b13ca278416689ed1cf6278c1be85b5072a279a01ac00500021b3c136801705be00941a9831f006a2e5c89e8961148e020417a853916b2481c09681bf094202c412e87650ec61cbc3a3874d033202a412c816b170617f476884e3095e19e404b40358df201745258965067a2d7457680b509322a52012c0ad0bee00d2002c0251d32001404c800320c200ca04cc005004a005c74c82f7013205c2069cecd153d026674c80010df62a8418d8a8a805b26bc04c89b0800b0094016800501a30bec00b826b014a42a482e914f0a52477480b80d1006e47dc07340d1a15202941358017010500160168f19004a3a6417b8017000a00043688039067e40e41a786651a360a8485f8302800b034c0168f19004a3a6417d801713d225845ca88a9114e2e1c03285ef086a000401c833f20720d3c7c88d1b01a20a8482280051951034e01282f70b9200b478c80251d32034c06b80010df60c6c4a583551675035e0698e9905f6000437d831b13a1034e78c801701ae1bec06940d785f6005c7ce40d189c211240b78689067e3e441b290491bf60614706876e805b009474c8001002e00e406b8017004a0bdc74c8001005a032604586190df63a8a01cc0c900720c6c07f403980722e52064c6ed0df62d3c18d8b98805b03640128e990002005c0168047063628dc5a5894b02da0c8c8818b62808f258c5ca8a4901a22baa016c0d9004a3a6400082df0df600b418d8949146a3dc4395871f0ec22b4c5ad8499057900b637d86ed01b2009417d84491d32000436882f7002e229c0238b990a52135c29c86891bf6028c1f1807b0696346c79791530c42143c01680c9231a2e9a03dc07b15d103660128e9900020bec17b8017227a1bec037808a81af42a4052826b05f6112417b80170a721a2404191f702a6003c0c4810681a72e241aa896280df269403789d081130c6c4a4405982f60c6c4de404796523fac5c74025808e00940b78f0705fa05940184047804a439c09e402581a6011c04482f505be009451389b7151a04a47638e7b157500960698525008e022417a801705be035c73d85450a8e3c7c0bb86792432001c012803b00b21b3c628403b80762cb2012c9ed13a6009402c40d78a4a37ec13580a5215239ec8198f5f0a92040c3ad81088077259401d8b9281a7011c00b80cf8002033c37d8b9706362d32067cb5106362e6a023c089008e09ac06790550061033e02390a904d6029404482f5002e39ec8198f5f0a92020a062c6f702c5011e06785250112005c16f80d30dee39ec2a285471e3e05dc18386792432035c023805900ca2aa202cccaf193a0c6c06240478a4a151c20b8f1f1cf604dc491903700b2011c72240d7972229248c28b2a81ab0c6c4a740d3819e149404482f5002e1bdc73d85450a8e3c7c4e88307136a27ac33c921913e60c6c2da8e68819f005c065c0cb00020c6c29840cb8df2482a044c08905f902fe4c98a0d17ae2b045cb80bf14b901664bc896f0b6a01ac02c40bf86460fe205bc55b1d1d022604480b70177439c1f440b78a8602268738088814709e48138c888113022405140b382b2020a051c017015e028a044c089015f0c6c0004089802e0222051d20b172d00260048f48813f027c51f832715bd027e191860281371c3c5514099933a3b344d6404393aa28ec4a780650085025634283c0811b41945a64087939e3b344d14081a03a2e5a03dc9e9148e01e44b0407392c22524484903d12a9005e00b80730a4a05d40c380ab030a0d2c10983110222054203cc065007901ce02080171d322252026c6cb1519010e56c8b55016213448ce403d84ba02c4626808719a900a60e58c0722a61544345866c803b24943758926802f005c19b904d20963bfc7838f19003a05d402680431d860a8c82784b5005209b40018213042a247c82e80011e4e044c0398f0700f201ec376803c80f71b3c3688145065e39c203cc99507da2f0c5f180650bde31b2039c0170086413c1368ec322020074036c1571415010e0408016807701942284017802e09ac01d8041866a0d4a01dc017222e14a428984f9215205d473680a504d6007401d8ec305f60d4c18f80411366288c53a8a93156e2a2456181290a6611d426387830d761a143c787d70f321bb403c86db06f62afc55985fd1a9d010602080cb134501067af9017022e0b7c020820300862b7c5698b0701661e5c37f87b5028a018c035894715e1010e0948203022e0b7c0218b1f16de2de426387830f2e1bfc376814d0116018c035894716c1010e08b80430d761a1478880010d9e1bb43af87610b761f6c36d80790bfa01b45e58bd508a6255c2a4810880db) (ReplayFast.packedGroup 6 0x28bc565893d16363c7458e403f8a32132c18d8a3d12a244ac5ab81291d9e1eb4296403193ae272200bcec3002d002e0058001000600140048edb0d12146437d8031007e011c2b6804d146e3b5c518843923962862026c04717e21cac38f8b63006d011e0028ec322922caa01fcec30df6146409586890a720b8c7f5831b201e013401f84d71d061adc02780471541013e3448ec31dae227475d404d8d123b0c5c88ed7170100c628c80051db61a2476180311296240449f89291dae1efc4a0912d0842250c1e2894480631a247f5831b026e1fd43f98ef912c5002e001800500123b6c0054017800a04c2005c0010d123b0c00285190df601640378ed70016005c18d85af1fba273200bc9a113c23f747e84013810e27a2005c8e911da3b344774003800a00247618539001613948798e29066645241a883570a82000c02f80130cfa15742b585690ba201c4747918d0542005c0008309019206fc3688d50802f002c0048333000a0d5c27291491c5243cc009867d0ad615a42ae85d100e23a3c8c682a10a72150402f800302863b0c00080c91d861bec3688d51037e05ec18d8aea80274264090920f075a3eda004c01b0012005c009805b019d002600b800900c2006c294905d015637ec29d8477000a0cfc2808ee11fde0d3425684b9097604ec001821d044243c4119838500ea013c8b28677009a322c36a803080c3006c00286f900c20004901826d223e018e5ac831b163d018637c80050002018437b8a5b04da447c523831b14690186030812b0df2005c0098073240e012c058802d0e561c7c3d886c680c3001400086f900120314136911f2279016e0029148805b2fc40168196802f005c00dc01b0029005e0048005002a09b4001835106720cfc02d8017019602fc5bb405b800a0d4400a826d014e150a027c2f3213a0ba44e4403184f6391a004c015000609b40188005009e016c33c8061002e032c5a68bd7210e017433780091c55018600a826d00621be4067404f802a09b40188005015a46340c0804f024219e402e85430175016e88391571da219dc8b7803a806300541368031000609b400281751d4a1b1419c8085062e016c1088e79017203ba00bc017169a0b845bb405d85b209e414f4057a2822d2a029c05316321bb458a40538dd63b8a028c9370dee24e2026c285190d012e04f8a47013e2ba41968b58809300147804019a06e006201ec03d065e0cc4516403da2be297a01bc003002900d620e85d7026500be6f08de3227e476a016cae912c202c45234029a3aa029c1a8402580fe2d2a011c08b0dda2de200ec6ed14b5005e1779162802b00141ab400f93fa281c4fa85b3110d00364fd8a0513e601a42da8886801702ac08f8180800b00140078f070016034401a400b800a09b400780151d32418400b800b00a21c4437780af151d002e007800504da00541a9809d1d320bec830816f1e323c1c29d8017001a14a426b905d1bf6028401480ab0002002c89e801d06362524156887f00ca0974630805701cd00764b08b59114e019412e81bf01ce3cd4630400b803a002c18d86ef1649002e00e82df00161bbc012400b815e002a006c2fb004600b400680af163d003617d8023005a00340578b4f1292273c59c8b451e22131c000875f0ec61b3c2dd874d0346120c0298b2f06c20e0c5a0402d973227a45ac8b8f018e2ca2011c2df003a1bbc0118025015e2c92012c0af0256253c0178b3e804702bc4ea401d80960b7c37789ef12ce2e34095802e802b003c783801705fa439c0b78165007a030a007c005003a003c0118005003a3c2c00a808e80470074002826d20aa008c17e401d803a3a6417d82f7002a001400b8025005a00dc50c80af143900de01b8a8901a62a4a01bc4cb006e01240578a6703162a0a024c9151d9a244a01bca91122e29ac2518a9c804b09b4012401d800a005401b805d04da005c0308525200205dc066809b003a012418d804c80c3005401b8005011e0176136905480a32a240578a9e808702bc523403d807a02bc040403d815e017201bc015002e0bf487380370aca289a01bc03715262b0489d8a88806f000436b831b0df22a3200ac005002a00f4007d0a9014a09b400b82fb035247dc0418e9f006e119400780610a921a8c87b8f5e807b0054854800504da3c2c00b82df00a20bd482a80431e1600f4031800106360232031c11723a63bd418f908880a300540028035806a0bf2021c091244100f602e8080806b09b4011c0a52152005c0594015800a008c74c82fb05ee09b400b8025002a00d401e804300a202bc51a405180020c6c51783551465010e5238a3d06aa291201ec99f015e268201ac903015e240200ac3531d320bdc00a834905f60bdc01a807b02da010c032803d1ef20002021c6bd1382276489e8589139d00d617d82f705be000401a805900ca04a4265814f005e1c6c56e8fd715cd00d6058825d007a335403186cf21b6359435482e4802b3a6417b82df002a00d44ca894912c202544aa4035806a1bbc06a8000806b1bbc4b3401585f6112474c82f705be005403d894910ae255449a86bd02da0c6c2a74015855e1a2474c82fb05ee146401a8001063624f44a1892911da1fb400a87bf1282106c0dd8944806b24fc477895d12a200547f5895b026e172c270836f017a0142011c035000a))) (q (ReplayFast.packedGroup 5 0x4c00b831b16722cbc0d1842f00ce133c7818b45022e135c7fe86b706c23d3200bcb291706019c2678ece802709b4020852b015a17dc114822d0126467a007c08912c1001e00380030092005a006c0052292002c0048003000e01b42728200801700148a4800b0006003c09486ef0df60004369800d16a6005c5ed8bc708660f1c019400b800a452400480030df60004006803900164732007c003001a00aa004c0090005002e19a800500150036002912080171a3427281351e520c4c16e805521a1002600291210035001e00291210007001400191490012022c74c800b02863c7c01b81770baa1bdc5b2800709a5002e0028003229200240458e990dee439c4ee40098012000c81d800522923a6400c805321ce3dd401b8177003e12b40df82e700ca3a5c86d8c62801300140018009001600dc0bb82e70849002e0048003001600148a48e9921ce39ec78f803702ee01142ea800d001e2842006c6f70019003e003800e80170024002800322923a6400590e7003d002e8c6850f0a1a14245ed80ad0a4a3a6400290e71cf60d441ab8f5d1eea00dc22184ab0dc20304190821f08ce3ee402e89d31376267c04c89ca8013001400191491d3200240098021000a452474c8f1f006e014400580268027439c0014009800a000c8a48e9922460062001c0030012004c00291490045002600280092292000c00b800511e900760218a34801300148a480030026007401580290011007600e80090026000c52f899516262f0c5f184351fa21cb438b8fdb00ca2b0a00ec0090026000c00e8025005305143768a5b15c200ca012c0030055007652f8995169e2c4c7668fd117321cac7aa871f022e0a745614009800a00248a48013000601b400291490006440400b4009800a45240048013000600a400e8145002e1a1400280010da21b3c376806d004a00dc5df900505c206fc3fd8bd50ebe16ec0d18bab00e20724017402980062f6c00b40098026000c50780030026237c470899514be001401e8b13016200a40048ed10076455a004c00300262f8c5e185ef001213945a7800517b219bc5618bc316262d3c5f182e1037e00d45e8853700ee00ba014cb4f14be14ac5ed80a3069240b45cc401780720002009c003000a4524014400b85ce01ac0df807d18c6071486e90db18e1000e0048ec30002002c0318009002e002476180051db6000c005801300961a2451a894915a63f44395871f00623b5c59784cf16b62a22018cad31fa21cac3a28ec3165205b45a5805709e22cbc0858a89055a16b41738fca8027004c4ec400b8002000c00280091db61a24761800b006214640648ed7007e) (q (ReplayFast.packedGroup 2 0x44029801921ce3d741ab803706a202c400f841704b6019418f91990b8d000600480031e0e00140038001224e0cd400e4001800a000c003826d224a002478380010dde0104526831b14750026002800300023c1c36780090d1a002c0068129000e09b476c912700820c7c01687290e5616ec3bd871f001e) (ReplayFast.packedGroup 0 0x826b002900060028003000244848a48e991e0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23046 : (runProg 6 (evenMask 217) (s23046,get4 s23046 0) p23046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h80 h84 h86 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u22 := (R u86 Z1095 86)
  have u94 := (R u96 (R u86 (R u78 Z1559 78) 86) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1056,Z5037,Z1056,Z1056⟩,⟨Z2025,Z6304,Z2025,Z2025⟩,⟨Z2796,(R Z7598 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z195 1),(R Z4452 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1306,(R (R Z5343 u84 84) u90 90),Z1306,Z1306⟩,⟨Z2175,Z6827,Z2175,Z2175⟩,Z2999⟩,⟨⟨Z398,(R Z4771 u90 90),Z398,Z398⟩,⟨Z1467,(R Z5567 u87 87),Z1467,Z1467⟩,⟨(R u109 Z2320 109),(R Z7142 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3320⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4884,(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R u107 Z1818 107),Z5719,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R Z4204 u90 90),Z35,Z35⟩,⟨(R u86 Z1137 86),(R Z5201 u84 84),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2054,(R Z6584 u94 94),Z2054,Z2054⟩,⟨(R Z2838 u87 87),(R Z7658 u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z282 78),Z4524,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1323,(R Z5369 u84 84),Z1323,Z1323⟩,⟨(R u43 Z2223 43),Z6863,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u78 Z498 78),(R Z4794 u84 84),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1583,(R Z5594 u90 90),Z1583,Z1583⟩,⟨(R u109 Z2356 109),(R Z7193 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3436⟩,⟨⟨(R Z772 u80 80),Z4926,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1870,Z5789,Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z7428,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4264 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1158,Z5254,Z1158,Z1158⟩,⟨Z2076,Z6741,Z2076,Z2076⟩,⟨(R u64 Z2860 64),(R Z7738 u94 94),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z335,Z4628,Z335,Z335⟩,⟨Z1388,(R Z5409 u84 84),Z1388,Z1388⟩,⟨(R u43 Z2243 43),(R Z7003 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z559,(R Z4829 u90 90),Z559,Z559⟩,⟨Z1610,(R Z5633 u90 90),Z1610,Z1610⟩,⟨(R Z2482 u128 128),(R (R Z7297 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3501⟩,⟨⟨Z953,(R Z4974 u87 87),Z953,Z953⟩,⟨Z1889,Z5829,Z1889,Z1889⟩,⟨Z2660,(R Z7457 u94 94),Z2660,Z2660⟩,Z3810⟩⟩,⟨⟨⟨Z139,(R Z4312 u84 84),Z139,Z139⟩,⟨Z1211,Z5307,Z1211,Z1211⟩,⟨Z2092,Z6794,Z2092,Z2092⟩,⟨(R u113 Z2928 113),(R Z7784 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z365,Z4708,Z365,Z365⟩,⟨Z1415,(R Z5528 u87 87),Z1415,Z1415⟩,⟨(R u107 Z2276 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z613 u80 80),Z4854,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1731,Z5675,Z1731,Z1731⟩,⟨(R u113 Z2514 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩,⟨⟨Z997,Z5003,Z997,Z997⟩,⟨Z1981,Z5863,Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z7527,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4068 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1067 u22 22),Z5046,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2038,Z6356,Z2038,Z2038⟩,⟨Z2809,(R Z7602 u94 94),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z226 65),(R Z4468 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1311,(R (R Z5347 u84 84) u90 90),Z1311,Z1311⟩,⟨Z2180,Z6842,Z2180,Z2180⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z405 u80 80),Z4779,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1489,(R Z5573 u87 87),Z1489,Z1489⟩,⟨(R u109 Z2324 109),Z7150,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4889,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1833,Z5728,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u86 Z1145 86) u94 94),(R Z5207 u84 84),(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨Z2059,(R Z6722 u94 94),Z2059,Z2059⟩,⟨(R u64 Z2842 64),Z7694,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u86 Z289 86),Z4536,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1327,(R Z5386 u84 84),Z1327,Z1327⟩,⟨(R u107 Z2228 107),Z6870,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3093⟩,⟨⟨(R u43 Z519 43),(R (R Z4813 u87 87) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1587,(R Z5603 u90 90),Z1587,Z1587⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7218 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3462⟩,⟨⟨Z776,Z4936,Z776,Z776⟩,⟨Z1876,Z5806,Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R Z7435 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4272 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1162,Z5264,Z1162,Z1162⟩,⟨Z2080,Z6758,Z2080,Z2080⟩,⟨Z2872,Z7764,Z2872,Z2872⟩⟩,⟨⟨Z348,Z4648,Z348,Z348⟩,⟨Z1395,(R Z5416 u84 84),Z1395,Z1395⟩,⟨(R u43 Z2247 43),(R Z7007 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z587 u16 16),(R Z4833 u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1624 u87 87),(R Z5642 u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7308 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3517⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4979 u90 90),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u109 Z1930 109),Z5836,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2668,(R Z7492 u94 94),Z2668,Z2668⟩,Z3825⟩⟩,⟨⟨⟨Z160,(R Z4380 u87 87),Z160,Z160⟩,⟨(R (R Z1227 u22 22) u32 32),(R (R Z5328 u84 84) u87 87),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨Z2096,Z6800,Z2096,Z2096⟩,⟨(R u62 Z2958 62),(R Z7789 u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4734,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1422,(R Z5537 u87 87),Z1422,Z1422⟩,⟨(R u45 Z2301 45),(R Z7086 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3263⟩,⟨⟨(R Z617 u80 80),Z4868,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1756,Z5683,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩,⟨⟨Z1001,Z5007,Z1001,Z1001⟩,⟨Z1991,Z5972,Z1991,Z1991⟩,⟨(R u113 Z2720 113),(R Z7533 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1122 86),Z5051,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2046,(R Z6458 u94 94),Z2046,Z2046⟩,⟨Z2815,(R Z7643 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z233 65),Z4488,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,(R Z5352 u84 84),Z1315,Z1315⟩,⟨Z2204,(R Z6848 u94 94),Z2204,Z2204⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z440 65),(R (R Z4785 u84 84) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1513 u94 94),(R Z5578 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),Z7164,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3380⟩,⟨⟨(R Z746 u16 16),Z4894,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1853,Z5739,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z7399,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4236,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1150,(R Z5238 u90 90),Z1150,Z1150⟩,⟨Z2063,Z6733,Z2063,Z2063⟩,⟨Z2847,(R Z7701 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z308,Z4592,Z308,Z308⟩,⟨Z1362,(R Z5396 u84 84),Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R Z6892 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u107 Z545 107),(R Z4818 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1591,(R Z5621 u90 90),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7248 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4941 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1881,Z5815,Z1881,Z1881⟩,⟨Z2646,Z7447,Z2646,Z2646⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4292 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1166,Z5286,Z1166,Z1166⟩,⟨Z2084,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2084,Z2084⟩,⟨Z2879,(R Z7773 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R Z352 u87 87),Z4672,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1401,(R (R Z5514 u87 87) u90 90),Z1401,Z1401⟩,⟨(R u43 Z2252 43),(R (R Z7054 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨(R Z591 u16 16),Z4838,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u96 (R (R Z1674 u80 80) u94 94) 96) u128 128),(R Z5647 u90 90),(R (R u96 (R (R Z1674 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1674 u80 80) u94 94) 96) u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3545⟩,⟨⟨(R Z988 u87 87),(R Z4987 u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1956,Z5846,Z1956,Z1956⟩,⟨(R Z2677 u84 84),Z7507,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3866⟩⟩,⟨⟨⟨Z176,(R Z4402 u87 87),Z176,Z176⟩,⟨(R u96 Z1247 96),(R (R Z5333 u84 84) u87 87),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2100,Z6808,Z2100,Z2100⟩,⟨Z2975,Z7813,Z2975,Z2975⟩⟩,⟨⟨Z380,Z4742,Z380,Z380⟩,⟨Z1429,(R Z5554 u87 87),Z1429,Z1429⟩,⟨(R u45 Z2311 45),Z7116,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4873,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1775,Z5694,Z1775,Z1775⟩,⟨Z2522,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2522,Z2522⟩,Z3635⟩,⟨⟨Z1005,Z5024,Z1005,Z1005⟩,⟨Z1995,Z6012,Z1995,Z1995⟩,⟨(R Z2757 u22 22),(R Z7537 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4108,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1128 86),(R (R Z5195 u84 84) u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2050,Z6488,Z2050,Z2050⟩,⟨Z2834,(R Z7654 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4504,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1319,(R Z5362 u84 84),Z1319,Z1319⟩,⟨(R u43 Z2213 43),(R Z6852 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3047⟩,⟨⟨Z475,(R Z4790 u84 84),Z475,Z475⟩,⟨(R Z1517 u94 94),(R Z5585 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3399⟩,⟨⟨Z750,Z4900,Z750,Z750⟩,⟨Z1862,Z5746,Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z7406,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4260 u84 84) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,(R Z5244 u90 90),Z1154,Z1154⟩,⟨Z2067,Z6737,Z2067,Z2067⟩,⟨(R u64 Z2854 64),(R Z7734 u94 94),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z328,Z4612,Z328,Z328⟩,⟨Z1382,(R Z5404 u84 84),Z1382,Z1382⟩,⟨(R u107 Z2239 107),(R Z6950 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u107 Z554 107),(R Z4823 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1602 96),(R Z5627 u90 90),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7261 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3495⟩,⟨⟨Z883,(R Z4951 u84 84),Z883,Z883⟩,⟨Z1885,Z5824,Z1885,Z1885⟩,⟨Z2651,(R Z7453 u94 94),Z2651,Z2651⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4300 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1173,Z5302,Z1173,Z1173⟩,⟨Z2088,Z6781,Z2088,Z2088⟩,⟨(R Z2890 u128 128),(R Z7779 u94 94),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z357,Z4692,Z357,Z357⟩,⟨Z1409,(R (R Z5520 u87 87) u90 90),Z1409,Z1409⟩,⟨(R u107 Z2272 107),(R (R Z7058 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3220 64)⟩,⟨⟨Z605,Z4848,Z605,Z605⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5658,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3564⟩,⟨⟨Z993,Z4997,Z993,Z993⟩,⟨Z1965,Z5856,Z1965,Z1965⟩,⟨Z2681,Z7519,Z2681,Z2681⟩,Z3881⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4420 u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1301 u90 90),(R (R Z5337 u84 84) u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6820 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨Z389,Z4747,Z389,Z389⟩,⟨Z1449,(R Z5561 u87 87),Z1449,Z1449⟩,⟨(R u109 Z2315 109),(R Z7138 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u109 Z659 109),Z4879,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1782,Z5701,Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3653⟩,⟨⟨Z1009,Z5031,Z1009,Z1009⟩,⟨Z2018,(R (R Z6242 u16 16) u80 80),Z2018,Z2018⟩,⟨(R u86 Z2779 86),(R Z7569 u94 94),(R u86 Z2779 86),(R u86 Z2779 86)⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4048,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1057,Z5042,Z1057,Z1057⟩,⟨Z2028,(R Z6314 u94 94),Z2028,Z2028⟩,⟨Z2797,(R Z7599 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z200 1),(R Z4456 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1308,(R (R Z5344 u84 84) u90 90),Z1308,Z1308⟩,⟨Z2176,Z6829,Z2176,Z2176⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z400 u80 80),Z4773,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1468,(R Z5569 u87 87),Z1468,Z1468⟩,⟨(R u109 Z2321 109),(R Z7143 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3322⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4885,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u107 Z1819 107),Z5720,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1140 86),(R Z5203 u84 84),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2055,(R Z6586 u94 94),Z2055,Z2055⟩,⟨(R Z2839 u87 87),Z7673,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z284 78),Z4528,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1324,(R Z5370 u84 84),Z1324,Z1324⟩,⟨(R u43 Z2224 43),Z6864,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3082⟩,⟨⟨(R u78 Z503 78),(R Z4795 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1584,(R Z5595 u90 90),Z1584,Z1584⟩,⟨(R u109 Z2357 109),Z7200,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3437⟩,⟨⟨(R Z773 u80 80),Z4932,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1873,Z5790,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z7429,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4266 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1159,Z5257,Z1159,Z1159⟩,⟨Z2077,Z6742,Z2077,Z2077⟩,⟨Z2867,(R Z7739 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z341,Z4632,Z341,Z341⟩,⟨Z1389,(R Z5411 u84 84),Z1389,Z1389⟩,⟨(R u43 Z2244 43),(R Z7004 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z565,(R Z4830 u90 90),Z565,Z565⟩,⟨Z1611,(R Z5637 u90 90),Z1611,Z1611⟩,⟨(R Z2483 u80 80),(R (R (R Z7298 u16 16) u80 80) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3506⟩,⟨⟨Z954,(R Z4975 u87 87),Z954,Z954⟩,⟨(R u45 Z1892 45),Z5831,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,(R Z7458 u94 94),Z2662,Z2662⟩,Z3813⟩⟩,⟨⟨⟨Z141,(R (R Z4370 u87 87) u90 90),Z141,Z141⟩,⟨(R (R Z1223 u22 22) u32 32),Z5309,(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨Z2093,Z6796,Z2093,Z2093⟩,⟨(R u113 Z2934 113),(R Z7785 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,Z4712,Z366,Z366⟩,⟨Z1416,(R Z5529 u87 87),Z1416,Z1416⟩,⟨(R u107 Z2277 107),(R (R Z7065 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z614 u80 80),Z4855,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1742,Z5676,Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3577⟩,⟨⟨Z998,Z5004,Z998,Z998⟩,⟨Z1982,Z5865,Z1982,Z1982⟩,⟨(R u113 Z2714 113),Z7529,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4072 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1076 86),Z5047,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2041,(R Z6366 u94 94),Z2041,Z2041⟩,⟨Z2810,(R Z7603 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z227 65),Z4472,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1312,(R (R Z5348 u84 84) u90 90),Z1312,Z1312⟩,⟨Z2201,Z6844,Z2201,Z2201⟩,(R u107 Z3033 107)⟩,⟨⟨Z406,Z4780,Z406,Z406⟩,⟨Z1503,(R Z5574 u87 87),Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z7152,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4890,(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1837,Z5729,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z7377 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4224,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u86 Z1146 86) u94 94),(R (R Z5222 u87 87) u90 90),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,⟨Z2060,Z6725,Z2060,Z2060⟩,⟨Z2843,Z7695,Z2843,Z2843⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4540,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1328,(R Z5389 u84 84),Z1328,Z1328⟩,⟨(R u107 Z2229 107),Z6871,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3094⟩,⟨⟨(R u43 Z522 43),(R Z4814 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1588,(R Z5604 u90 90),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7229 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4938 u84 84) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1877,Z5807,Z1877,Z1877⟩,⟨Z2626,Z7441,Z2626,Z2626⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4280 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1163,Z5265,Z1163,Z1163⟩,⟨Z2081,(R (R Z6764 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2873,(R Z7770 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z349 u87 87),Z4652,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1397,(R (R Z5509 u87 87) u90 90),Z1397,Z1397⟩,⟨(R u43 Z2249 43),(R (R Z7037 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z588 u16 16),(R Z4834 u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 Z1656 96),(R Z5643 u90 90),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2490 49),(R (R Z7310 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3519⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4980 u90 90),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u109 Z1931 109),Z5838,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,Z7501,Z2671,Z2671⟩,Z3830⟩⟩,⟨⟨⟨Z161,(R Z4388 u87 87),Z161,Z161⟩,⟨(R u96 (R u86 Z1241 86) 96),(R (R Z5329 u84 84) u87 87),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨Z2097,Z6801,Z2097,Z2097⟩,⟨(R u62 Z2959 62),(R Z7791 u94 94),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4737 u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1423,(R Z5538 u87 87),Z1423,Z1423⟩,⟨(R u45 Z2306 45),Z7087,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z618,Z4869,Z618,Z618⟩,⟨Z1768,Z5686,Z1768,Z1768⟩,⟨(R u113 Z2519 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3598⟩,⟨⟨Z1002,Z5008,Z1002,Z1002⟩,⟨Z1992,Z5984,Z1992,Z1992⟩,⟨(R u113 Z2725 113),(R Z7534 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z3996 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1124 86),Z5053,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2047,(R Z6460 u94 94),Z2047,Z2047⟩,⟨Z2818,Z7646,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),Z4496,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,(R Z5358 u84 84),Z1316,Z1316⟩,⟨Z2206,(R Z6849 u94 94),Z2206,Z2206⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z446 65),(R (R Z4786 u84 84) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1514 u94 94),(R Z5580 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R (R Z7173 u16 16) u80 80),Z2329,Z2329⟩,Z3392⟩,⟨⟨(R Z747 u16 16),Z4895,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1856,Z5740,Z1856,Z1856⟩,⟨Z2574,(R Z7402 u94 94),Z2574,Z2574⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4240,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,(R Z5239 u90 90),Z1151,Z1151⟩,⟨Z2064,Z6734,Z2064,Z2064⟩,⟨(R u64 Z2848 64),(R Z7702 u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z309,Z4596,Z309,Z309⟩,⟨Z1366,(R Z5398 u84 84),Z1366,Z1366⟩,⟨(R u107 Z2236 107),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u107 Z547 107),(R Z4820 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1592,(R Z5622 u90 90),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7255,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4947 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1882,Z5817,Z1882,Z1882⟩,⟨Z2647,Z7449,Z2647,Z2647⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4294 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z5291,Z1167,Z1167⟩,⟨Z2085,(R (R Z6773 u16 16) u80 80),Z2085,Z2085⟩,⟨Z2882,(R Z7776 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z353,Z4676,Z353,Z353⟩,⟨Z1404,(R (R Z5516 u87 87) u90 90),Z1404,Z1404⟩,⟨(R u107 Z2269 107),(R (R Z7055 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨Z593,Z4843,Z593,Z593⟩,⟨(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128),(R Z5649 u90 90),(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128)⟩,⟨(R u113 Z2507 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3546⟩,⟨⟨Z990,(R Z4988 u90 90),Z990,Z990⟩,⟨Z1959,Z5851,Z1959,Z1959⟩,⟨(R Z2678 u84 84),Z7510,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3868⟩⟩,⟨⟨⟨Z185,(R Z4404 u87 87),Z185,Z185⟩,⟨Z1254,(R (R Z5334 u84 84) u87 87),Z1254,Z1254⟩,⟨Z2101,(R Z6809 u94 94),Z2101,Z2101⟩,⟨Z2986,Z7823,Z2986,Z2986⟩⟩,⟨⟨Z383,Z4743,Z383,Z383⟩,⟨Z1433,(R Z5556 u87 87),Z1433,Z1433⟩,⟨(R u45 Z2312 45),(R Z7128 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4875,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1779,Z5697,Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R (R Z7357 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3639⟩,⟨⟨Z1006,Z5025,Z1006,Z1006⟩,⟨Z1996,(R (R Z6108 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u86 Z2764 86),Z7543,(R u86 Z2764 86),(R u86 Z2764 86)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1131 86),(R Z5196 u84 84),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2051,(R Z6534 u94 94),Z2051,Z2051⟩,⟨(R Z2835 u87 87),(R Z7655 u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4512,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1320,(R Z5364 u84 84),Z1320,Z1320⟩,⟨(R u43 Z2214 43),(R Z6853 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3052⟩,⟨⟨(R u78 Z486 78),(R Z4791 u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u62 Z1526 62),(R Z5587 u90 90),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u45 Z2334 45),(R (R Z7186 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3432⟩,⟨⟨Z761,Z4902,Z761,Z761⟩,⟨Z1863,Z5747,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z7409,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4261 u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R Z5246 u90 90),Z1155,Z1155⟩,⟨Z2068,Z6738,Z2068,Z2068⟩,⟨(R u64 Z2855 64),(R Z7735 u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z330,Z4620,Z330,Z330⟩,⟨Z1383,(R Z5405 u84 84),Z1383,Z1383⟩,⟨(R u107 Z2240 107),(R Z6973 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u107 Z556 107),(R Z4825 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1604 96),(R Z5628 u90 90),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7263 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3496⟩,⟨⟨(R Z906 u22 22),(R (R Z4966 u87 87) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1886,Z5825,Z1886,Z1886⟩,⟨Z2653,(R Z7454 u94 94),Z2653,Z2653⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4302 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z5303,Z1201,Z1201⟩,⟨Z2089,(R Z6784 u94 94),Z2089,Z2089⟩,⟨(R Z2891 u128 128),(R Z7780 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z359,Z4696,Z359,Z359⟩,⟨Z1410,(R Z5521 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2273 107),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3237⟩,⟨⟨Z607,Z4850,Z607,Z607⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5659,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3569⟩,⟨⟨Z994,Z4998,Z994,Z994⟩,⟨Z1967,Z5857,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z7520,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3883⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4444 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1302 u90 90),(R (R Z5339 u84 84) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6821,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2996 u90 90)⟩,⟨⟨Z391,Z4748,Z391,Z391⟩,⟨(R u96 Z1458 96),(R Z5562 u87 87),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u109 Z2316 109),(R Z7139 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u109 Z660 109),Z4880,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1784,Z5702,Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3654⟩,⟨⟨Z1010,Z5032,Z1010,Z1010⟩,⟨Z2020,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2020,Z2020⟩,⟨(R Z2781 u126 126),Z7584,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1063 u22 22),Z5043,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2029,(R Z6316 u94 94),Z2029,Z2029⟩,⟨Z2807,(R Z7600 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z221 65),(R Z4460 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,(R (R Z5345 u84 84) u90 90),Z1309,Z1309⟩,⟨Z2177,Z6833,Z2177,Z2177⟩,(R u43 Z3018 43)⟩,⟨⟨Z402,Z4776,Z402,Z402⟩,⟨Z1471,(R Z5571 u87 87),Z1471,Z1471⟩,⟨(R u109 Z2322 109),Z7146,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4886,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u107 Z1827 107),Z5726,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u86 Z1142 86) u94 94),(R Z5204 u84 84),(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z2056,(R Z6588 u94 94),Z2056,Z2056⟩,⟨Z2840,Z7683,Z2840,Z2840⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4532,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨Z1325,(R Z5372 u84 84),Z1325,Z1325⟩,⟨(R u43 Z2225 43),Z6867,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3087⟩,⟨⟨(R Z509 u90 90),(R Z4796 u84 84),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1585,(R Z5597 u90 90),Z1585,Z1585⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7203,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3439⟩,⟨⟨(R Z774 u80 80),Z4933,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1874,Z5792,Z1874,Z1874⟩,⟨(R u113 Z2614 113),Z7432,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4268 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,Z5260,Z1160,Z1160⟩,⟨Z2078,Z6745,Z2078,Z2078⟩,⟨Z2869,Z7759,Z2869,Z2869⟩⟩,⟨⟨Z344,Z4636,Z344,Z344⟩,⟨Z1391,(R Z5412 u84 84),Z1391,Z1391⟩,⟨(R u43 Z2245 43),(R Z7005 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z579,(R Z4831 u90 90),Z579,Z579⟩,⟨Z1614,(R Z5638 u90 90),Z1614,Z1614⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7302 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3510⟩,⟨⟨Z958,(R Z4976 u87 87),Z958,Z958⟩,⟨(R u109 Z1918 109),Z5832,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2665,(R Z7459 u94 94),Z2665,Z2665⟩,Z3817⟩⟩,⟨⟨⟨Z158,(R (R Z4372 u87 87) u90 90),Z158,Z158⟩,⟨(R Z1224 u22 22),Z5311,(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2094,(R Z6797 u94 94),Z2094,Z2094⟩,⟨(R u113 Z2937 113),(R Z7787 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z369,Z4720,Z369,Z369⟩,⟨Z1417,(R Z5531 u87 87),Z1417,Z1417⟩,⟨(R u107 Z2278 107),(R (R Z7066 u16 16) u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3261 u128 128)⟩,⟨⟨Z615,Z4856,Z615,Z615⟩,⟨Z1754,Z5677,Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3578⟩,⟨⟨Z999,Z5005,Z999,Z999⟩,⟨Z1983,Z5867,Z1983,Z1983⟩,⟨(R u113 Z2718 113),(R Z7531 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1077 86),Z5048,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2043,(R Z6368 u94 94),Z2043,Z2043⟩,⟨Z2811,Z7608,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z231 65),Z4480,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1313,(R (R Z5349 u84 84) u90 90),Z1313,Z1313⟩,⟨Z2202,Z6845,Z2202,Z2202⟩,(R u107 Z3035 107)⟩,⟨⟨(R u65 Z434 65),Z4781,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1506,(R Z5576 u87 87),Z1506,Z1506⟩,⟨(R u109 Z2326 109),Z7155,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3372⟩,⟨⟨Z724,Z4891,Z724,Z724⟩,⟨Z1849,Z5731,Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4228,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u86 Z1147 86) u94 94),(R Z5230 u87 87),(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨Z2061,Z6731,Z2061,Z2061⟩,⟨Z2844,(R Z7697 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z4544,(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨Z1330,(R Z5392 u84 84),Z1330,Z1330⟩,⟨(R u107 Z2230 107),Z6872,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3098⟩,⟨⟨(R u43 Z531 43),(R Z4815 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1589,(R Z5605 u90 90),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7239 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4939 u84 84) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z5808,Z1879,Z1879⟩,⟨Z2628,Z7442,Z2628,Z2628⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4284 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1164,Z5267,Z1164,Z1164⟩,⟨Z2082,(R (R Z6767 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2876,(R Z7771 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R Z350 u87 87),Z4656,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1398,(R (R Z5512 u87 87) u90 90),Z1398,Z1398⟩,⟨(R u43 Z2250 43),(R Z7044 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨Z589,(R Z4835 u90 90),Z589,Z589⟩,⟨(R u96 (R (R Z1672 u80 80) u94 94) 96),(R Z5644 u90 90),(R u96 (R (R Z1672 u80 80) u94 94) 96),(R u96 (R (R Z1672 u80 80) u94 94) 96)⟩,⟨(R u49 Z2495 49),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3540⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4982 u90 90),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1939,Z5842,Z1939,Z1939⟩,⟨Z2675,(R Z7503 u94 94),Z2675,Z2675⟩,Z3854⟩⟩,⟨⟨⟨Z164,(R Z4392 u87 87),Z164,Z164⟩,⟨(R u96 (R u86 Z1242 86) 96),(R (R Z5331 u84 84) u87 87),(R u96 (R u86 Z1242 86) 96),(R u96 (R u86 Z1242 86) 96)⟩,⟨Z2098,Z6802,Z2098,Z2098⟩,⟨Z2962,(R Z7792 u94 94),Z2962,Z2962⟩⟩,⟨⟨(R Z377 u16 16),(R Z4738 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1427,(R Z5539 u87 87),Z1427,Z1427⟩,⟨(R u45 Z2308 45),(R Z7098 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u45 Z634 45),Z4870,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1771,Z5689,Z1771,Z1771⟩,⟨(R u113 Z2520 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3613⟩,⟨⟨Z1003,Z5009,Z1003,Z1003⟩,⟨Z1993,(R Z5994 u94 94),Z1993,Z1993⟩,⟨(R u113 Z2726 113),(R Z7535 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z3998 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1125 86),Z5055,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2048,Z6476,Z2048,Z2048⟩,⟨Z2821,(R Z7652 u94 94),Z2821,Z2821⟩⟩,⟨⟨Z247,Z4498,Z247,Z247⟩,⟨Z1317,(R Z5359 u84 84),Z1317,Z1317⟩,⟨(R u43 Z2210 43),(R Z6850 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z455,(R Z4787 u84 84),Z455,Z455⟩,⟨(R Z1515 u94 94),(R Z5581 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z7177 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3394⟩,⟨⟨(R Z748 u16 16),Z4897,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1858,Z5743,Z1858,Z1858⟩,⟨Z2575,Z7404,Z2575,Z2575⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4244,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1152,(R Z5242 u90 90),Z1152,Z1152⟩,⟨Z2065,Z6735,Z2065,Z2065⟩,⟨(R u64 Z2849 64),(R Z7703 u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z310,Z4604,Z310,Z310⟩,⟨Z1371,(R Z5402 u84 84),Z1371,Z1371⟩,⟨(R u107 Z2237 107),Z6932,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3102⟩,⟨⟨(R u107 Z548 107),(R Z4821 u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u96 Z1599 96),(R Z5624 u90 90),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7258 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4948 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1883,Z5819,Z1883,Z1883⟩,⟨Z2648,Z7450,Z2648,Z2648⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4296 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,Z5297,Z1168,Z1168⟩,⟨Z2086,(R (R Z6774 u16 16) u80 80),Z2086,Z2086⟩,⟨Z2885,(R Z7777 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z354,Z4680,Z354,Z354⟩,⟨Z1407,(R (R Z5517 u87 87) u90 90),Z1407,Z1407⟩,⟨(R u107 Z2270 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u62 Z3176 62)⟩,⟨⟨Z594,Z4844,Z594,Z594⟩,⟨(R (R u96 (R Z1676 u80 80) 96) u128 128),(R Z5651 u90 90),(R (R u96 (R Z1676 u80 80) 96) u128 128),(R (R u96 (R Z1676 u80 80) 96) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3547⟩,⟨⟨Z991,(R Z4990 u90 90),Z991,Z991⟩,⟨Z1962,Z5853,Z1962,Z1962⟩,⟨(R Z2679 u84 84),Z7512,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3875⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4408 u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1255,(R (R Z5335 u84 84) u87 87),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6810,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2993 u126 126),Z7827,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z385,Z4745,Z385,Z385⟩,⟨(R u96 Z1445 96),(R Z5558 u87 87),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2313 109),Z7129,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4876,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1780,Z5698,Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R (R Z7360 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3641⟩,⟨⟨Z1007,Z5026,Z1007,Z1007⟩,⟨Z2006,(R Z6134 u94 94),Z2006,Z2006⟩,⟨(R u86 Z2773 86),Z7552,(R u86 Z2773 86),(R u86 Z2773 86)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1133 86),(R Z5197 u84 84),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2052,(R Z6576 u94 94),Z2052,Z2052⟩,⟨(R Z2836 u87 87),(R Z7656 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z275 78),Z4518,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1321,(R Z5365 u84 84),Z1321,Z1321⟩,⟨(R u43 Z2216 43),(R Z6854 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3061⟩,⟨⟨(R u78 Z492 78),(R Z4792 u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u32 32),(R Z5589 u90 90),(R (R (R Z1540 u14 14) u22 22) u32 32),(R (R (R Z1540 u14 14) u22 22) u32 32)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7191,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3433⟩,⟨⟨Z764,(R Z4921 u84 84),Z764,Z764⟩,⟨Z1866,Z5749,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R Z7414 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4262 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1156,Z5247,Z1156,Z1156⟩,⟨Z2069,(R Z6739 u94 94),Z2069,Z2069⟩,⟨(R u64 Z2857 64),(R Z7736 u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z331,Z4624,Z331,Z331⟩,⟨Z1385,(R Z5407 u84 84),Z1385,Z1385⟩,⟨(R u107 Z2241 107),(R Z6992 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u107 Z557 107),(R Z4826 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1605 96),(R Z5629 u90 90),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2435,(R (R Z7293 u16 16) u80 80),Z2435,Z2435⟩,Z3498⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z4968 u87 87),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1887,Z5827,Z1887,Z1887⟩,⟨Z2654,(R Z7455 u94 94),Z2654,Z2654⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4304 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1207,Z5304,Z1207,Z1207⟩,⟨Z2090,Z6788,Z2090,Z2090⟩,⟨(R Z2892 u128 128),(R Z7782 u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z360,Z4700,Z360,Z360⟩,⟨Z1411,(R Z5524 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2274 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3252⟩,⟨⟨Z611,Z4851,Z611,Z611⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5660,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩,⟨⟨Z995,Z4999,Z995,Z995⟩,⟨Z1968,Z5859,Z1968,Z1968⟩,⟨(R u49 Z2688 49),(R Z7522 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3884⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4448 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1304 u90 90),(R (R Z5340 u84 84) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6823,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z392,Z4750,Z392,Z392⟩,⟨(R (R Z1463 u84 84) u90 90),(R Z5563 u87 87),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R u109 Z2317 109),(R Z7140 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u109 Z663 109),Z4882,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1789 43),Z5704,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3671⟩,⟨⟨Z1014,Z5033,Z1014,Z1014⟩,⟨Z2021,(R (R Z6288 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2787,(R Z7588 u94 94),Z2787,Z2787⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4060 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1064 u22 22),Z5044,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2032,Z6332,Z2032,Z2032⟩,⟨Z2808,(R Z7601 u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z225 65),(R Z4466 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1310,(R (R Z5346 u84 84) u90 90),Z1310,Z1310⟩,⟨Z2178,(R Z6839 u94 94),Z2178,Z2178⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z403 u80 80),Z4778,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1477,(R Z5572 u87 87),Z1477,Z1477⟩,⟨(R u109 Z2323 109),Z7149,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3328⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4888,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u107 Z1828 107),Z5727,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R (R Z7374 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u86 Z1143 86) u94 94),(R Z5205 u84 84),(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z2058,(R Z6592 u94 94),Z2058,Z2058⟩,⟨Z2841,(R Z7688 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z288 78),Z4534,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1326,(R Z5385 u84 84),Z1326,Z1326⟩,⟨(R u107 Z2226 107),Z6869,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3092⟩,⟨⟨Z512,(R Z4798 u84 84),Z512,Z512⟩,⟨Z1586,(R Z5600 u90 90),Z1586,Z1586⟩,⟨(R u109 Z2360 109),(R Z7206 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3460⟩,⟨⟨(R Z775 u80 80),Z4934,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1875,Z5798,Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z7434,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4270 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,Z5263,Z1161,Z1161⟩,⟨Z2079,Z6746,Z2079,Z2079⟩,⟨Z2870,Z7761,Z2870,Z2870⟩⟩,⟨⟨(R Z347 u87 87),Z4640,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1394,(R Z5414 u84 84),Z1394,Z1394⟩,⟨(R u43 Z2246 43),(R Z7006 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z586 u16 16),(R Z4832 u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1617,(R Z5639 u90 90),Z1617,Z1617⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7305 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3512⟩,⟨⟨Z959,(R Z4978 u87 87),Z959,Z959⟩,⟨(R u109 Z1925 109),Z5834,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,Z7474,Z2666,Z2666⟩,Z3818⟩⟩,⟨⟨⟨Z159,(R Z4376 u87 87),Z159,Z159⟩,⟨(R (R Z1225 u22 22) u32 32),(R (R (R Z5327 u84 84) u87 87) u90 90),(R (R Z1225 u22 22) u32 32),(R (R Z1225 u22 22) u32 32)⟩,⟨Z2095,Z6798,Z2095,Z2095⟩,⟨Z2942,(R Z7788 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z372,Z4728,Z372,Z372⟩,⟨Z1421,(R Z5534 u87 87),Z1421,Z1421⟩,⟨(R u45 Z2299 45),(R Z7073 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z616 u80 80),Z4858,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1755,Z5681,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R (R Z7343 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3579⟩,⟨⟨Z1000,Z5006,Z1000,Z1000⟩,⟨Z1985,Z5870,Z1985,Z1985⟩,⟨(R u113 Z2719 113),(R Z7532 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1094 u87 87),Z5050,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2044,Z6384,Z2044,Z2044⟩,⟨Z2812,(R Z7634 u94 94),Z2812,Z2812⟩⟩,⟨⟨(R u65 Z232 65),Z4484,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1314,(R (R Z5351 u84 84) u90 90),Z1314,Z1314⟩,⟨Z2203,Z6846,Z2203,Z2203⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z437 65),Z4783,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1507,(R Z5577 u87 87),Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z7158,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3375⟩,⟨⟨Z736,Z4893,Z736,Z736⟩,⟨Z1850,Z5738,Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4232,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1149,(R Z5235 u90 90),Z1149,Z1149⟩,⟨Z2062,(R (R Z6732 u16 16) u80 80),Z2062,Z2062⟩,⟨(R u64 Z2845 64),(R Z7700 u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z300,Z4552,Z300,Z300⟩,⟨Z1360,(R Z5393 u84 84),Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z6876,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u107 Z542 107),(R Z4817 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1590,(R Z5620 u90 90),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7246,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4940 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1880,Z5810,Z1880,Z1880⟩,⟨Z2645,(R Z7444 u94 94),Z2645,Z2645⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4288 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1165,Z5284,Z1165,Z1165⟩,⟨Z2083,(R (R Z6769 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2878,(R Z7772 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R Z351 u87 87),Z4664,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1399,(R (R Z5513 u87 87) u90 90),Z1399,Z1399⟩,⟨(R u43 Z2251 43),(R (R Z7053 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 (R u62 Z3171 62) 64)⟩,⟨⟨(R Z590 u16 16),(R Z4837 u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u96 (R Z1673 u94 94) 96) u128 128),(R Z5646 u90 90),(R (R u96 (R Z1673 u94 94) 96) u128 128),(R (R u96 (R Z1673 u94 94) 96) u128 128)⟩,⟨(R u49 Z2505 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3543⟩,⟨⟨(R Z986 u84 84),(R Z4986 u90 90),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1955,Z5844,Z1955,Z1955⟩,⟨(R Z2676 u84 84),Z7506,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3861⟩⟩,⟨⟨⟨Z165,(R Z4396 u87 87),Z165,Z165⟩,⟨(R u86 Z1243 86),(R (R Z5332 u84 84) u87 87),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2099,Z6806,Z2099,Z2099⟩,⟨(R u62 Z2965 62),Z7812,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4740,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1428,(R Z5541 u87 87),Z1428,Z1428⟩,⟨(R u45 Z2310 45),(R Z7109 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4872,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1772,Z5693,Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩,⟨⟨Z1004,Z5011,Z1004,Z1004⟩,⟨Z1994,(R Z5996 u94 94),Z1994,Z1994⟩,⟨(R u62 Z2748 62),(R Z7536 u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z4000 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4104,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1127 86),(R (R Z5194 u84 84) u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2049,Z6486,Z2049,Z2049⟩,⟨Z2830,(R Z7653 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z270 u22 22),Z4500,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1318,(R Z5360 u84 84),Z1318,Z1318⟩,⟨(R u43 Z2212 43),(R Z6851 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z459,(R Z4788 u84 84),Z459,Z459⟩,⟨(R Z1516 u94 94),(R Z5583 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z7178 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3395⟩,⟨⟨(R Z749 u16 16),Z4898,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1859,Z5744,Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z7405,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4252,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1153,(R Z5243 u90 90),Z1153,Z1153⟩,⟨Z2066,Z6736,Z2066,Z2066⟩,⟨(R u64 Z2851 64),Z7708,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z320,Z4608,Z320,Z320⟩,⟨Z1381,(R Z5403 u84 84),Z1381,Z1381⟩,⟨(R u107 Z2238 107),(R Z6937 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u107 Z551 107),(R Z4822 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1601 96),(R Z5626 u90 90),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7259 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4949 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1884,Z5823,Z1884,Z1884⟩,⟨Z2650,Z7451,Z2650,Z2650⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4298 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1169,Z5298,Z1169,Z1169⟩,⟨Z2087,Z6779,Z2087,Z2087⟩,⟨(R Z2888 u128 128),(R Z7778 u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z356,Z4684,Z356,Z356⟩,⟨Z1408,(R (R Z5518 u87 87) u90 90),Z1408,Z1408⟩,⟨(R u107 Z2271 107),(R (R Z7057 u16 16) u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3211⟩,⟨⟨Z599,Z4845,Z599,Z599⟩,⟨(R (R u96 (R (R Z1677 u80 80) u94 94) 96) u128 128),Z5654,(R (R u96 (R (R Z1677 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1677 u80 80) u94 94) 96) u128 128)⟩,⟨(R u113 Z2509 113),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3551⟩,⟨⟨Z992,Z4991,Z992,Z992⟩,⟨Z1964,Z5854,Z1964,Z1964⟩,⟨(R Z2680 u84 84),(R Z7513 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3880⟩⟩,⟨⟨⟨Z189,(R Z4412 u87 87),Z189,Z189⟩,⟨Z1293,(R (R Z5336 u84 84) u87 87),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6812,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨Z386,Z4746,Z386,Z386⟩,⟨(R u96 Z1446 96),(R Z5560 u87 87),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u109 Z2314 109),(R Z7137 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u109 Z657 109),Z4878,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,Z5699,Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3652⟩,⟨⟨Z1008,Z5030,Z1008,Z1008⟩,⟨Z2017,(R Z6136 u94 94),Z2017,Z2017⟩,⟨(R u86 Z2776 86),Z7562,(R u86 Z2776 86),(R u86 Z2776 86)⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4200 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1134 86),(R Z5200 u84 84),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2053,(R Z6582 u94 94),Z2053,Z2053⟩,⟨(R Z2837 u87 87),(R Z7657 u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4520,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1322,(R Z5368 u84 84),Z1322,Z1322⟩,⟨(R u43 Z2222 43),Z6857,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u78 Z496 78),(R Z4793 u84 84),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1572,(R Z5593 u90 90),Z1572,Z1572⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7192,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3434⟩,⟨⟨Z767,(R Z4924 u90 90),Z767,Z767⟩,⟨Z1869,Z5751,Z1869,Z1869⟩,⟨(R u113 Z2603 113),(R Z7425 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4263 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1157,Z5253,Z1157,Z1157⟩,⟨Z2072,Z6740,Z2072,Z2072⟩,⟨(R u64 Z2858 64),(R Z7737 u94 94),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z333,Z4626,Z333,Z333⟩,⟨Z1387,(R Z5408 u84 84),Z1387,Z1387⟩,⟨Z2242,(R Z7002 u94 94),Z2242,Z2242⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z558 107),(R Z4827 u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 Z1608 96),(R Z5631 u90 90),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2457 u16 16),(R (R Z7296 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3500⟩,⟨⟨Z941,(R Z4970 u87 87),Z941,Z941⟩,⟨Z1888,Z5828,Z1888,Z1888⟩,⟨Z2659,(R Z7456 u94 94),Z2659,Z2659⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4310 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1208,Z5306,Z1208,Z1208⟩,⟨Z2091,Z6793,Z2091,Z2091⟩,⟨Z2893,(R Z7783 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z363,Z4706,Z363,Z363⟩,⟨Z1413,(R Z5527 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2275 107),(R (R Z7061 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3255⟩,⟨⟨(R Z612 u80 80),Z4853,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5662,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3574⟩,⟨⟨Z996,Z5001,Z996,Z996⟩,⟨Z1972,Z5861,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z7525,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3885⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4450 u90 90),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1305 u90 90),(R (R Z5341 u84 84) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,Z6824,Z2155,Z2155⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨Z395,(R Z4770 u87 87),Z395,Z395⟩,⟨Z1466,(R Z5565 u87 87),Z1466,Z1466⟩,⟨(R u109 Z2319 109),(R Z7141 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩,⟨⟨(R u78 Z715 78),Z4883,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u107 Z1815 107),Z5706,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩,⟨⟨Z1042,Z5035,Z1042,Z1042⟩,⟨Z2022,Z6296,Z2022,Z2022⟩,⟨Z2795,(R Z7597 u94 94),Z2795,Z2795⟩,Z4036⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23046 ok23046)
