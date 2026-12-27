import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s27236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 86867861569566) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 140752455024682) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 8707628905994274553894) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 94566053838892) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297862) (lf 6936741458422261956616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 1062947375842476080) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697059465) (lf 1144021519011135528) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031301390908245950482) (lf 954875276826345536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729159) (lf 1062942977795899404) (lf 729159) (lf 729159)) (node (lf 1153054011731837160) (lf 1153035866567475262) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 999903581552459926) (lf 756683910288834576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16912982188) (lf 1044957718224109576) (lf 16912982188) (lf 16912982188)) (node (lf 1024093) (lf 6936741465019331723284) (lf 1024093) (lf 1024093)) (lf 14020088513050138345532))) (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 11342749833) (lf 86869472444446) (lf 11342749833) (lf 11342749833)) (node (lf 8560226109437932765320) (lf 950367286131720252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 8707709970787567370278) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3020005387) (lf 3375473) (lf 3020005387) (lf 3020005387)) (node (lf 34637770743823) (lf 7822347324439237607470) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750395977) (lf 8707709954294892953608) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 1044949469739221040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 112161125400640) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512780695877238806) (lf 139646433230912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630359) (lf 1062947375842476044) (lf 1630359) (lf 1630359)) (node (lf 68727597867061) (lf 1153051260938453072) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 794649) (lf 1134986279256588304) (lf 794649) (lf 794649)) (node (lf 17114325151) (lf 116011227922444) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 8707718968091217477652) (lf 942183) (lf 942183)) (lf 139104127525053))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 1080956277062369320) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 1099005867393450088) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 882798990016774186) (lf 1925227) (lf 1925227))) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458745999) (lf 139646432968756) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178595529) (lf 738671705165299724) (lf 132505178595529) (lf 132505178595529)) (node (lf 131407143362735) (lf 9002947954557074407474) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10268893319) (lf 139651063988288) (lf 10268893319) (lf 10268893319)) (node (lf 1491096) (lf 954875277631717452) (lf 1491096) (lf 1491096)) (node (lf 119311240331416) (lf 140750642249740) (lf 119311240331416) (lf 119311240331416)) (lf 8523800631)) (node (node (lf 1351717) (lf 9298239956233342550032) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1004393987374891044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 765702099828031524) (lf 1876069) (lf 1876069)) (lf 9445881521099734106334))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926672416805) (lf 1080958476085526572) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472298815684) (lf 1071931485486940168) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727060930637) (lf 8560145027595900534826) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854093) (lf 878297595049787416) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 100062001102902) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728659) (lf 1071946878649925644) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 8707746011679214305340) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 253979) (lf 138549404860512) (lf 253979) (lf 253979)) (node (lf 855787295240175770) (lf 9372026969911710318676) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056403) (lf 8781451897892126474254) (lf 2056403) (lf 2056403)) (lf 8389615723)) (node (node (lf 88859811120682653817520134) (lf 8855193846986918133790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302198343) (lf 1062965521677123622) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 8560136017098110894116) (lf 15906676933) (lf 15906676933)) (lf 3211529)))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1144001175226941470) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 127558314950704) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 846767993437683750) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 3228003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637904994347) (lf 1135002771930906670) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 1153014972222357512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590605) (lf 855787287454646320) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13959831694) (lf 107213927219244) (lf 13959831694) (lf 13959831694)) (node (lf 1089971177395601554) (lf 113256140750912) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038938879508502) (lf 97859890708492) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153054011597586640) (lf 1153051259730493502) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 253977) (lf 783705506442493968) (lf 253977) (lf 253977)) (node (lf 35738356146207) (lf 116008409006092) (lf 35738356146207) (lf 35738356146207)) (node (lf 794719) (lf 801722100888240148) (lf 794719) (lf 794719)) (lf 139105067245805))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 1134993975838441502) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 1062965523153518652) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1153029267886997542) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5167751181) (lf 3506545) (lf 5167751181) (lf 5167751181)) (node (lf 61027123585039) (lf 9298113871936450363438) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750395921) (lf 8560172030501967134728) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090831) (lf 1062977062656868400) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83572884127876) (lf 116561319460928) (lf 83572884127876) (lf 83572884127876)) (node (lf 12282388631) (lf 139646433427520) (lf 12282388631) (lf 12282388631)) (node (lf 6510288981) (lf 936852081955274764) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 1153051262549065832) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4362280977) (lf 8855337954478412857360) (lf 4362280977) (lf 4362280977)) (node (lf 140200551768223) (lf 127557509644300) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990885) (lf 9002947938064399990804) (lf 1990885) (lf 1990885)) (lf 9445872513899808129212))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131685) (lf 7822338313941447966760) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 140753327775852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1098971775351783466) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 113256140750900) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724066449) (lf 882786895388639244) (lf 114912724066449) (lf 114912724066449)) (node (lf 8855513644349823500462) (lf 9003056040948131495986) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546503) (lf 109964249792584) (lf 10671546503) (lf 10671546503)) (node (lf 12819341483) (lf 954876377143345230) (lf 12819341483) (lf 12819341483)) (node (lf 1007699) (lf 140751447654412) (lf 1007699) (lf 1007699)) (lf 17114783927)) (node (node (lf 95119098552453) (lf 774702702281457688) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 950362886474530852) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1153014974101405732) (lf 7047258149) (lf 7047258149)) (lf 9408965512754617893054))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124849165) (lf 918828887084367916) (lf 33538124849165) (lf 33538124849165)) (node (lf 100948774286038799349235726) (lf 1152999579059339272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 1153029268155433002) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3288473615) (lf 1144021517937393688) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672337) (lf 7527172402059630149686) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762089264516544363790356) (lf 91262686642188) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 8781587031169715273788) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269907) (lf 1135039060579942512) (lf 1269907) (lf 1269907)) (node (lf 1126003272882405530) (lf 1135039055815180400) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056347) (lf 1153029266276384782) (lf 2056347) (lf 2056347)) (lf 16980599027)) (node (node (lf 127005875314855) (lf 783713200876404766) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 122606955397162) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1153029267752779812) (lf 15369543845) (lf 15369543845)) (lf 3178765)))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 9371846796239801221150) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 17181597744) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642343) (lf 1098969576328527910) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 927837185984954414) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 1062924286098276360) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 1062952873400696880) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3422740499) (lf 107214061436974) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412517) (lf 116554675683392) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 114354578391052) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 1153049061109858372) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080579601) (lf 819734301314039824) (lf 2080579601) (lf 2080579601)) (node (lf 69823216672815) (lf 122606686879756) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827023) (lf 1098959680723877908) (lf 1827023) (lf 1827023)) (lf 141304224719069))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783114616866) (lf 7600842277067709333544) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15772262603) (lf 140750105600060) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 1153049059096592422) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 1135002771931463726) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843385361) (lf 9003074032256896827400) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058031) (lf 140753326932016) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 116558232961156) (lf 13087014976) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282290327) (lf 9298077857433082495048) (lf 12282290327) (lf 12282290327)) (node (lf 6510288969) (lf 1098981670956531724) (lf 6510288969) (lf 6510288969)) (node (lf 134706416615636) (lf 1153052362329145452) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 303139) (lf 927820694518611984) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 17181597708) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 9003074038853966594068) (lf 1892547) (lf 1892547)) (lf 69826975227967))) (node (node (node (lf 10134610055) (lf 3375437) (lf 10134610055) (lf 10134610055)) (node (lf 33538124898341) (lf 8855392010868080934952) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323589) (lf 140753864745076) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 8707664936990316838954) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198828687) (lf 3506559) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189365777) (lf 8053850164) (lf 26941189365777) (lf 26941189365777)) (node (lf 1080978823360118928) (lf 765702099425329164) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1974385) (lf 1153052358436831282) (lf 1974385) (lf 1974385))) (node (node (lf 1677893641) (lf 112163273048140) (lf 1677893641) (lf 1677893641)) (node (lf 12685041819) (lf 113257751511118) (lf 12685041819) (lf 12685041819)) (node (lf 1810643) (lf 140753058463756) (lf 1810643) (lf 1810643)) (lf 1693419988264583272)) (node (node (lf 8412490009117514285188) (lf 83569326686232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 1062965521542905892) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 1044925280483147812) (lf 7852564549) (lf 7852564549)) (lf 141304291885296))) (node (node (node (lf 110511187370119) (lf 3408215) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460059301) (lf 1080958476085624876) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967755) (lf 738665108900970504) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 9003056036550084984874) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361882121) (lf 107212987432990) (lf 44531361882121) (lf 44531361882121)) (node (lf 62126769446929) (lf 918844280247222336) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771093) (lf 1098969576328445964) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 1153049060572987452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 499725) (lf 684626314640162832) (lf 499725) (lf 499725)) (node (lf 68723839311925) (lf 950349690455752712) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321741) (lf 738671705970737172) (lf 6510321741) (lf 6510321741)) (lf 17114816747)) (node (node (lf 127005875298439) (lf 86867861471262) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503777927) (lf 950363986388828202) (lf 15503777927) (lf 15503777927)) (node (lf 7047274567) (lf 8707908128071660404772) (lf 7047274567) (lf 7047274567)) (lf 3326221)))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 954849988864278558) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 1044957721042681906) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 8781451911086266007590) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 3195245) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060943) (lf 95665565204526) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523123217) (lf 1153019370268934152) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298226494919463764140) (lf 140750239547440) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 13087014964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950764670996) (lf 1144030862041055296) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728663) (lf 134148203610124) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 1153055658179723332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6509813777) (lf 954842291477413904) (lf 6509813777) (lf 6509813777)) (node (lf 12819292319) (lf 14965669900) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 1153019371074240532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304224522429))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664843) (lf 900812289283194920) (lf 96218878664843) (lf 96218878664843)) (node (lf 8634004080183119200394) (lf 1098994320709419076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 9003083055948826001446) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 116553870213172) (lf 131403384971407) (lf 131403384971407)) (node (lf 101553901350691461164236816) (lf 78068546912268) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140203773485263) (lf 8707718984583891894322) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691192343) (lf 13087211584) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 1080973869248675912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 936856480001851404) (lf 8120901657) (lf 8120901657)) (lf 8523817079)) (node (node (lf 1351843) (lf 79172891050000) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 116008409235476) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 7674593222366639472676) (lf 1925283) (lf 1925283)) (lf 14093884494345342271550))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 9372026945722454507560) (lf 59927477723179) (lf 59927477723179)) (node (lf 990906280989769924) (lf 846751500762972168) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224444023324234301610) (lf 8707709972986590625834) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842271574514024582) (lf 79171279937552) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62125695688745) (lf 1135039055815114804) (lf 62125695688745) (lf 62125695688745)) (node (lf 696403) (lf 882795691481792524) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 8707718990081450033212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280490633) (lf 1080980471888609364) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819194011) (lf 1135023662652194900) (lf 12819194011) (lf 12819194011)) (node (lf 1827019) (lf 140753863868428) (lf 1827019) (lf 1827019)) (lf 1693419988130267224)) (node (node (lf 30239724216359) (lf 83570937561112) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 140752454975524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 7674647265562168016932) (lf 16443580645) (lf 16443580645)) (lf 3293443))) (node (node (node (lf 110510650499205) (lf 3375457) (lf 110510650499205) (lf 110510650499205)) (node (lf 103365704237220) (lf 7527172396562072010796) (lf 103365704237220) (lf 103365704237220)) (node (lf 131405532717255) (lf 747672308155727880) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127639725) (lf 1153052357899960362) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288473609) (lf 107212987695134) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 1080973869248479296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8117540287063797563540) (lf 846770192460890124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 1153052359107919932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 4228112399) (lf 711647912404434960) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810925) (lf 122604673695752) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369941) (lf 1153011674492731412) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 8486322021408760414342) (lf 900806791725056030) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 1062965521945559082) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1153052357497307172) (lf 6912794663) (lf 6912794663)) (lf 3391773))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 1080950779504230430) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 116011093688368) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 9002776811174164250662) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 129754989961380) (lf 1135001672419639340) (lf 129754989961380) (lf 129754989961380)) (node (lf 8191291231262545068174) (lf 8560054936911655288840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091597) (lf 1071954575231434800) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731948680) (lf 94568939257900) (lf 9731948680) (lf 9731948680)) (node (lf 12282388627) (lf 112156629106752) (lf 12282388627) (lf 12282388627)) (node (lf 974937) (lf 1071950177184858124) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 8707908142365311565886) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 999903581552459918) (lf 774698305040252944) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 1098994316682887176) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 7674611227969055965204) (lf 14832804045) (lf 14832804045)) (lf 14020088509751603462204))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 15637749925) (lf 1134993975838244894) (lf 15637749925) (lf 15637749925)) (node (lf 8560262138234951729288) (lf 1004410481660166204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 1153024869840420902) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3020038157) (lf 3441009) (lf 3020038157) (lf 3020038157)) (node (lf 61027123585067) (lf 954858784957300782) (lf 61027123585067) (lf 61027123585067)) (node (lf 62127843418185) (lf 1153024867827154952) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856700463) (lf 1062963868517138480) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704687637) (lf 112163272884288) (lf 5704687637) (lf 5704687637)) (node (lf 11437512784544503480342) (lf 131949449314368) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023575) (lf 1071954575231434764) (lf 2023575) (lf 2023575)) (node (lf 66528305913909) (lf 1153052360450097232) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 532497) (lf 1143993478645547024) (lf 532497) (lf 532497)) (node (lf 105015642808479) (lf 122608297689100) (lf 105015642808479) (lf 105015642808479)) (node (lf 106994141370981130044981282) (lf 1153025968144105492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445872513900345131228))) (node (node (node (lf 882795696851320965) (lf 3178821) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 15772016811) (lf 92367030321192) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 140753059340392) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 936842186350526506) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 3441021) (lf 96217938927759) (lf 96217938927759)) (node (lf 855780147877691534) (lf 109957605818420) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858284177) (lf 765693303332175884) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773255855) (lf 1153035865762168882) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282175639) (lf 918844288233209928) (lf 12282175639) (lf 12282175639)) (node (lf 12215189656) (lf 1080976068271931468) (lf 12215189656) (lf 12215189656)) (node (lf 761931) (lf 1044949469739221004) (lf 761931) (lf 761931)) (lf 17114783987)) (node (node (lf 29140078370853) (lf 711652308303462424) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 950352990869733412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 6936741473815424745508) (lf 7315726437) (lf 7315726437)) (lf 9445881521099733975230))) (node (node (node (lf 79791760605864921497911300) (lf 3293521) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350157) (lf 94566053478444) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 140746615259144) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1153025969620500522) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898509) (lf 107212584779800) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695672361) (lf 100063611715638) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 1098968476816801804) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1153029269363392572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579283) (lf 138551552344160) (lf 10671579283) (lf 10671579283)) (node (lf 1126004373065187498) (lf 131949449314400) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728667) (lf 8707709957593427836942) (lf 1728667) (lf 1728667)) (lf 8523833459)) (node (node (lf 100617059377319) (lf 756691606870229022) (lf 100617059377319) (lf 100617059377319)) (node (lf 6912811079) (lf 1062972118746890278) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 8707709969688055742500) (lf 15906676901) (lf 15906676901)) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 900806793335734302) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 129756532932656) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 936839987327270950) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3309923) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189349391) (lf 819750796135940142) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 846751500763267080) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 882808885621522480) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114358941237384) (lf 95668450885678) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538661834773) (lf 1080977167783411776) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777875) (lf 103358119936012) (lf 1777875) (lf 1777875)) (node (lf 1990771) (lf 1153052359242137662) (lf 1990771) (lf 1990771))) (node (node (lf 253969) (lf 79169132593168) (lf 253969) (lf 253969)) (node (lf 69823350956079) (lf 116009482878988) (lf 69823350956079) (lf 69823350956079)) (node (lf 778319) (lf 846758097833033748) (lf 778319) (lf 778319)) (lf 139105067245757))) (node (node (node (lf 1409392645) (lf 3162419) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 774711499179786280) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1062972120223285308) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 8560226090190170095654) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 9371900848231422787630) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 1153029265873731592) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090799) (lf 1099005860212703280) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954846693886673028) (lf 6442975267) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577388723) (lf 7600977402648716738632) (lf 16577388723) (lf 16577388723)) (node (lf 5973385289) (lf 1044938474622779404) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980628) (lf 9003083092232709718120) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6509764625) (lf 7600977371862391160848) (lf 6509764625) (lf 6509764625)) (node (lf 1144019320927797406) (lf 127558314950668) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876163) (lf 1153035863748902932) (lf 1876163) (lf 1876163)) (lf 9335178535360133824700))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350187) (lf 8855355982071061905448) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082885) (lf 140753327874156) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 140748897255466) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955787) (lf 3408255) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176664227982) (lf 116554675683380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178579089) (lf 936830091722391564) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762365821102) (lf 1153049059901898802) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12282224791) (lf 1135017070347386952) (lf 12282224791) (lf 12282224791)) (node (lf 12819341467) (lf 8855392031758801862734) (lf 12819341467) (lf 12819341467)) (node (lf 1007691) (lf 1062977062656868364) (lf 1007691) (lf 1007691)) (lf 16577781943)) (node (node (lf 125905692598437) (lf 774702703086764056) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342661) (lf 1004406082002976804) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 801730896981262372) (lf 7852630117) (lf 7852630117)) (lf 141304359002353))) (node (node (node (lf 92918464454791) (lf 3490133) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723173) (lf 927836086473326636) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465358) (lf 8707529810309797806088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 8560226092389193351210) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44533509398543) (lf 86865713848350) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416572945) (lf 7600977392753112088630) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 801731996492808204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 1153035866433257532) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269899) (lf 1144052856904466556) (lf 1269899) (lf 1269899)) (node (lf 1126004372394033306) (lf 116009886015530) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 9224371956932425629850) (lf 1153035863346249742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980599019)) (node (node (lf 127004935774343) (lf 7379481342685233922078) (lf 127004935774343) (lf 127004935774343)) (node (lf 13490512007) (lf 950357389318963242) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 8560226089090658467876) (lf 1892455) (lf 1892455)) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331929608) (lf 918821191845249054) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 128106595131529) (lf 17181696048) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227529) (lf 140748628820006) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2885804043) (lf 3309929) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060967) (lf 954858784151830574) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523155985) (lf 1071931485487235080) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368016167084) (lf 1071960072789655600) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403094675) (lf 10939269172) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 1080980466318344256) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 127550328537100) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 9003074065242245660740) (lf 16443662515) (lf 16443662515))) (node (node (lf 4362330137) (lf 900799095143661584) (lf 4362330137) (lf 4362330137)) (node (lf 69823216672799) (lf 116009885581324) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 140747420860436) (lf 2089183) (lf 2089183)) (lf 141304224719037))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 783718700582027304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 140752455172156) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 8781713119864653971494) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384971431) (lf 100059853537332) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 1153051256106614792) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735759) (lf 1099009158747635760) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116558434312324) (lf 131952334995520) (lf 116558434312324) (lf 116558434312324)) (node (lf 16577388711) (lf 927851480844189768) (lf 16577388711) (lf 16577388711)) (node (lf 8120967257) (lf 140750105313292) (lf 8120967257) (lf 8120967257)) (node (lf 1135041812513980628) (lf 1153055660864077932) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 319523) (lf 8855364976076177129488) (lf 319523) (lf 319523)) (node (lf 565315) (lf 17181696012) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1153051256911921172) (lf 1892515) (lf 1892515)) (lf 14093884496544902529118))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 1080956277062631464) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960662733) (lf 639585914816921608) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 1153019372550635562) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 138546787385396) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823360086160) (lf 90163174998028) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856946281) (lf 1153055656971763762) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893333) (lf 113260637192270) (lf 10268893333) (lf 10268893333)) (node (lf 16845873331) (lf 1135020364117311566) (lf 16845873331) (lf 16845873331)) (node (lf 1810635) (lf 1099008059235991564) (lf 1810635) (lf 1810635)) (lf 1693419988264583256)) (node (node (lf 1026913085091496068) (lf 1080947480969347096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747289221) (lf 1062972118612672548) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1062939679261065252) (lf 7852564517) (lf 7852564517)) (lf 17249059056))) (node (node (node (lf 110512261111943) (lf 3424599) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125925) (lf 94566053576748) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858300559) (lf 8560027915313891016712) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 1153049059365027882) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288473613) (lf 86867861331998) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 927851479636181056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 134705007206549) (lf 140748628738060) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363561) (lf 8781713131959281877052) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 4093812749) (lf 8855121781696298680336) (lf 4093812749) (lf 4093812749)) (node (lf 4362575917) (lf 1004392885984198664) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 7231862348601457147924) (lf 8389402717) (lf 8389402717)) (lf 2089211)) (node (node (lf 6715398561535624495238) (lf 819741997895434270) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486430125394151096454) (lf 950367284923760682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 1153049058962374692) (lf 7047274535) (lf 7047274535)) (lf 3162383)))) (node (node (node (node (lf 1597579) (lf 3195179) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 954849990474891294) (lf 11342766217) (lf 11342766217)) (node (lf 128107668906121) (lf 1062965522482430002) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 1153019372282200102) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3244397) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743847) (lf 1135002771931004974) (lf 34637770743847) (lf 34637770743847)) (node (lf 62128917192783) (lf 7231970428395444469768) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 1044942872669356080) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 100066497396790) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 131948912312384) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 17180262412) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 8781695128555888640080) (lf 2007157) (lf 2007157))) (node (node (lf 6510092319) (lf 79171280175120) (lf 6510092319) (lf 6510092319)) (node (lf 17114325175) (lf 116010422517772) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 7674692292762348781588) (lf 843877) (lf 843877)) (lf 139104664527069))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 918826688061112360) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 140752455237700) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 1153055656166457382) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431691) (lf 3219847) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105872015) (lf 6442975284) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858317001) (lf 801718802353078284) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485231) (lf 1153025970157371442) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691241495) (lf 138549404860480) (lf 3691241495) (lf 3691241495)) (node (lf 12282306713) (lf 109959216627784) (lf 12282306713) (lf 12282306713)) (node (lf 14564368585) (lf 1044942872669356044) (lf 14564368585) (lf 14564368585)) (lf 8121147447)) (node (node (lf 1368227) (lf 1134986279256850448) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 950367283447365652) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 8560036937906308562980) (lf 1990851) (lf 1990851)) (lf 141304358985967))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 94562295382060) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062963875027697860) (lf 936823494652559368) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 8781496949281563050026) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 89619862126608) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 900819985864589366) (lf 35737416622097) (lf 35737416622097)) (node (lf 1745107) (lf 936838887815544844) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1153025970828460092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563877013) (lf 1144030866671910996) (lf 14563877013) (lf 14563877013)) (node (lf 16845889707) (lf 1144030862041153620) (lf 16845889707) (lf 16845889707)) (node (lf 2056415) (lf 8560054940210190172174) (lf 2056415) (lf 2056415)) (lf 2056315)) (node (node (lf 88858040197222780681601030) (lf 756691603112132638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 950352991003951142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 8707664933691781955620) (lf 15638241477) (lf 15638241477)) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763674276) (lf 7822320301741961707564) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 113813078204559) (lf 8560036922513145774088) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 1153055656434892842) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435957257) (lf 92369916002344) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491159056) (lf 109959216431168) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834406036) (lf 855777391849848844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 1153055657642852412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86441664369572064459407374) (lf 6420223621556246741008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 950362884595482632) (lf 8389107765) (lf 8389107765)) (node (lf 761941) (lf 8707610881700160389140) (lf 761941) (lf 761941)) (lf 14020088513050675347548)) (node (node (lf 8486322024707295297670) (lf 918821190502973470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1071972721200316458) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1153055656032239652) (lf 16040927463) (lf 16040927463)) (lf 3440925))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 86869472182302) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527523827993837576) (lf 122608163455024) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911047) (lf 1153014974235623462) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261243017) (lf 3162467) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 954858784151732270) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 8707628889501600137224) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091565) (lf 1098976173398310960) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114358941237384) (lf 107213926957100) (lf 114358941237384) (lf 114358941237384)) (node (lf 16308953267) (lf 1080976068271767616) (lf 16308953267) (lf 16308953267)) (node (lf 729111) (lf 1098971775351734284) (lf 729111) (lf 729111)) (node (lf 1153054011731837136) (lf 1153049060707205182) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 999903581552427150) (lf 774698307187736592) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356211759) (lf 140751649439752) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980353237) (lf 8707628896098669903892) (lf 16980353237) (lf 16980353237)) (lf 141304224768237))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 1144001175227203614) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 1044951124644003900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205353373736) (lf 1153025969352065062) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5167521805) (lf 3457393) (lf 5167521805) (lf 5167521805)) (node (lf 34637770711055) (lf 8855392014166615818286) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388905489) (lf 8707718961494147710984) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438094895) (lf 1071971067906097200) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108257235091) (lf 113260637044800) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292339) (lf 1144046255204073536) (lf 12819292339) (lf 12819292339)) (node (lf 9076798002143725928598) (lf 140749434142732) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329169461) (lf 1153055658985029712) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 794641) (lf 7527172381168909221904) (lf 794641) (lf 794641)) (node (lf 140200551833775) (lf 116011630624780) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892581) (lf 8707745989688981749780) (lf 1892581) (lf 1892581)) (lf 9445872513900345131196))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 7822320299542938452008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 140753059438696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1044928579018031146) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124972175) (lf 3506557) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176664260774) (lf 954875276826345524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595473) (lf 81367081844748) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 8707908135768241799218) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 927851487487967304) (lf 10671546515) (lf 10671546515)) (node (lf 1376408) (lf 112158239883340) (lf 1376408) (lf 1376408)) (node (lf 1007709) (lf 1062963868517138444) (lf 1007709) (lf 1007709)) (lf 16577880247)) (node (node (lf 88255274414894044227608610) (lf 711652310450946072) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 116009482977316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 8560054952304818077732) (lf 7852597349) (lf 7852597349)) (lf 9445881521099197104318))) (node (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59927477755949) (lf 819749694476828716) (lf 59927477755949) (lf 59927477755949)) (node (lf 61028331806735) (lf 639585917098639368) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 8560172049193664806954) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140973577) (lf 107212585041944) (lf 1140973577) (lf 1140973577)) (node (lf 35737416605713) (lf 1135007169977516086) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 140748494503948) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 8560226102284798001212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671579275) (lf 139648916504672) (lf 10671579275) (lf 10671579275)) (node (lf 1126004373065187482) (lf 138546787582048) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056395) (lf 1153024868229808142) (lf 2056395) (lf 2056395)) (lf 8523833451)) (node (node (lf 96218610196615) (lf 774706001621647390) (lf 96218610196615) (lf 96218610196615)) (node (lf 4899528711) (lf 140752454991910) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 1153024869706203172) (lf 16443547845) (lf 16443547845)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 8855337962174994251806) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 129757338239024) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 1044926379994775590) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793297612932) (lf 3342691) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 900815587818078254) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523156041) (lf 936823494652854280) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307497500845) (lf 936852081955274800) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13959831688) (lf 107214061174830) (lf 13959831688) (lf 13959831688)) (node (lf 64325524299827) (lf 113257751363648) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827033) (lf 104457765781516) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 1153055657777070142) (lf 7852679219) (lf 7852679219))) (node (node (lf 532511) (lf 79171280076816) (lf 532511) (lf 532511)) (node (lf 69823350956063) (lf 122606552645644) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 936830091722620948) (lf 1040479) (lf 1040479)) (lf 139105067180221))) (node (node (node (lf 2483134469) (lf 3424565) (lf 2483134469) (lf 2483134469)) (node (lf 25841543503883) (lf 774711501327269928) (lf 25841543503883) (lf 25841543503883)) (node (lf 7181295691) (lf 140750105501756) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388489) (lf 1153035864956862502) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 95665565466670) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192777) (lf 1153035862943596552) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 140753058463792) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116558434312338) (lf 10939531328) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819292327) (lf 918844281589432392) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 1062952873400696844) (lf 8120901717) (lf 8120901717)) (node (lf 138554908754148) (lf 1153052362060709992) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 6510092313) (lf 918813495263854608) (lf 6510092313) (lf 6510092313)) (node (lf 4362592305) (lf 129756532932620) (lf 4362592305) (lf 4362592305)) (node (lf 1925351) (lf 8707908119275567382548) (lf 1925351) (lf 1925351)) (lf 9445872510601273245884))) (node (node (node (lf 11208302727) (lf 3424585) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131661) (lf 8855364989270316662824) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 140753462091886) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 7674647268860702900266) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365801) (lf 1080980466318344244) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178546321) (lf 1062930883167813644) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762097385646) (lf 9003074055346641010738) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282159239) (lf 1144024269602144328) (lf 12282159239) (lf 12282159239)) (node (lf 16845889725) (lf 9371900865823608832078) (lf 16845889725) (lf 16845889725)) (node (lf 1007643) (lf 1071984262045827084) (lf 1007643) (lf 1007643)) (lf 1144050111280365750)) (node (node (lf 774711505958748292) (lf 927825091357048856) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125908377215173) (lf 1044951123033391140) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 846766893926055972) (lf 7315693637) (lf 7315693637)) (lf 141304291885296))) (node (node (node (lf 110510650499207) (lf 3539285) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 954857684640202796) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 1153002877594271752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824868412175078228012) (lf 1153035865225297962) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1140957193) (lf 89620801388574) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446953) (lf 100063611977782) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726246480931749908) (lf 1044926379994693644) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 8707908141265799938108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 172045) (lf 5829855753602429288464) (lf 172045) (lf 172045)) (node (lf 1548349) (lf 116007603634184) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9003083042754686468110) (lf 1810525) (lf 1810525)) (lf 2072827)) (node (node (lf 100617059360903) (lf 783713203023888414) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503843527) (lf 950362886877184042) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 9002947946860493013028) (lf 7449944167) (lf 7449944167)) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 9371864810638310735902) (lf 11342766245) (lf 11342766245)) (node (lf 128107668971721) (lf 950367285460631602) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 8560090982201348735014) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 95663954591790) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 140746615554056) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 1098981670956531760) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 13086752820) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 116556286296128) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 129749620228108) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 1153051260133146692) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509813785) (lf 918813493921579024) (lf 6509813785) (lf 6509813785)) (node (lf 69823216607263) (lf 122606955347980) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826975) (lf 7674647256766074994708) (lf 1826975) (lf 1826975)) (lf 141304224653533))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 10994736873683535806474) (lf 8855220874082240544808) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772278987) (lf 140751649882174) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461640) (lf 9003074048749571244070) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 81605370723237347941498886) (lf 3473785) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904783) (lf 109955995140148) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901283135817486237712) (lf 1153052355618258952) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735727) (lf 140753461166128) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 131954482479168) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 8855365006862502707272) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 1062953972912341004) (lf 8120901705) (lf 8120901705)) (node (lf 138554908639444) (lf 1153055660998295662) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 352291) (lf 954842292282884112) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 950352989393338382) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1153055654958497812) (lf 1990891) (lf 1990891)) (lf 14093884496544902398014))) (node (node (node (lf 13355835527) (lf 3440973) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 92367030583336) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629957) (lf 765686706262343688) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 7231970447087142141994) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842271574581174410) (lf 89619861864464) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 35737416622121) (lf 139646433230900) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080978823225868432) (lf 801730896981164044) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856946225) (lf 7674701321951836094524) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893321) (lf 113262784675918) (lf 10268893321) (lf 10268893321)) (node (lf 12684976283) (lf 1080980466318442580) (lf 12684976283) (lf 12684976283)) (node (lf 2056413) (lf 140753326931980) (lf 2056413) (lf 2056413)) (lf 13872496543863466164312)) (node (node (lf 1026915284114751620) (lf 7822338305145354944536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 1071972720797663268) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 1098968476816900132) (lf 6778560549) (lf 6778560549)) (lf 17249042672))) (node (node (node (lf 84122371432581) (lf 3490135) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884139) (lf 1135001672419377196) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967751) (lf 8707601867903835865096) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873069) (lf 9003074050948594499626) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435957261) (lf 89620801650718) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191848) (lf 954873077803057216) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 134704470204565) (lf 93461709930508) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 9003074060844199149628) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998019837231116) (lf 6198817656675055681552) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 8389140541) (lf 1004393985495842824) (lf 8389140541) (lf 8389140541)) (node (lf 794717) (lf 7674584206371291693076) (lf 794717) (lf 794717)) (lf 2056435)) (node (node (lf 8486322024707362447522) (lf 7822239229252087496734) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 950373881993625642) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 9003074047650059616292) (lf 7449927719) (lf 7449927719)) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 9298113863140357341214) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 140751649783858) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 7010609516003201613862) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3309933) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 1144009971319963694) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 7674692286165279014920) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 1062957271447273520) (lf 1957999) (lf 1957999))) (node (node (lf 1677893651) (lf 109962102112320) (lf 1677893651) (lf 1677893651)) (node (lf 34638307680295) (lf 8053850176) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 936846584397053964) (lf 1826967) (lf 1826967)) (node (lf 66528306159669) (lf 9003056057440805912656) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 204817) (lf 1080943082922835984) (lf 204817) (lf 204817)) (node (lf 12819226783) (lf 116011093688332) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 8707709960891962720276) (lf 876645) (lf 876645)) (lf 139104664527037))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 954855485616947240) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 140752455336016) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110232232) (lf 801734195516145706) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746023) (lf 8053588020) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178595533) (lf 846754799297871884) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 8707746006181656166450) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893331) (lf 138551552344128) (lf 10268893331) (lf 10268893331)) (node (lf 12215189656) (lf 927853679867445324) (lf 12215189656) (lf 12215189656)) (node (lf 14564368537) (lf 1062957271447273484) (lf 14564368537) (lf 14564368537)) (lf 8523800691)) (node (node (lf 1400995) (lf 1143993478645809168) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 1062965520469164052) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 8707610890496253411364) (lf 1990819) (lf 1990819)) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 954857684640104492) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062970472298815690) (lf 1044909887320064008) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129722712141) (lf 9002857878166480322602) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9346855575561) (lf 79171280199696) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446959) (lf 927841584031465526) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728707) (lf 1044925280483049484) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 7674728343549600366652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877001) (lf 10939727968) (lf 14563877001) (lf 14563877001)) (node (lf 12013887643) (lf 1080980466855444564) (lf 12013887643) (lf 12013887643)) (node (lf 1826971) (lf 1153014972625010702) (lf 1826971) (lf 1826971)) (lf 8523849851)) (node (node (lf 88859811120685952419553314) (lf 7379454321087469649950) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172895966150788) (lf 122606686961702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1153019372147982372) (lf 15638241445) (lf 15638241445)) (lf 3514795))) (node (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 129753983303844) (lf 954857685445673004) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405532717199) (lf 1153012773199069192) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 936846584397054000) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398537) (lf 107213658521640) (lf 44533509398537) (lf 44533509398537)) (node (lf 91882494649641645356941328) (lf 1144024264971190336) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9002984002601856041108) (lf 882798990016725004) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347153) (lf 8707746012778725933118) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 105014032031887) (lf 756683906530738192) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107757) (lf 1004406080123928584) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1153012774004375572) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675347516)) (node (node (lf 1384489) (lf 927828389891932190) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 1098994318964588586) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 765703199339659302) (lf 16577798375) (lf 16577798375)) (lf 3359007))))) (node (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 1134993975837982750) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 116011630624816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 801731996492890150) (lf 16040911015) (lf 16040911015))) (node (node (lf 6198790635083801870468) (lf 3195235) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189349415) (lf 95663954493486) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 8781415865796572561416) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 140749434142768) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114358941237384) (lf 94568939520044) (lf 114358941237384) (lf 114358941237384)) (node (lf 16308920467) (lf 954876376337989696) (lf 16308920467) (lf 16308920467)) (node (lf 974919) (lf 140748897206284) (lf 974919) (lf 974919)) (node (lf 1153054011731804368) (lf 9003074061943710777406) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 8191210140077751713934) (lf 783705504295010320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956087) (lf 140752454746120) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980353229) (lf 1153014973027663892) (lf 16980353229) (lf 16980353229)) (lf 141304224768189))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 15637749897) (lf 1080950780041494558) (lf 15637749897) (lf 15637749897)) (node (lf 8560262142083443753096) (lf 1044957721713770556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 8560172046994641551398) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 954858786567913518) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 1153025967338799112) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 140751447654448) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235077) (lf 113262784528448) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388647) (lf 138546787582016) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 882808885621522444) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 9003074085033454960744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 794689) (lf 7600959357463881646096) (lf 794689) (lf 794689)) (node (lf 140200551833759) (lf 122608700391436) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925349) (lf 8560226080294565445652) (lf 1925349) (lf 1925349)) (lf 9445872513900345000124))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 900812290893873192) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1099008065611399276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 1062942977795948586) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (node (lf 1071952929991475342) (lf 112156629106740) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178579145) (lf 846758097832804364) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 8781695112063214223410) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12282159251) (lf 954873085252239432) (lf 12282159251) (lf 12282159251)) (node (lf 12819341491) (lf 1144026463994642508) (lf 12819341491) (lf 12819341491)) (node (lf 680011) (lf 1071971067906097164) (lf 680011) (lf 680011)) (lf 17114783975)) (node (node (lf 88255274378863047984037892) (lf 6420223625954293252120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 122606552743972) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 8707628904894762926116) (lf 7047258181) (lf 7047258181)) (lf 9445881518900173848766))) (node (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416781) (lf 900814488306450476) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465414) (lf 6936615357632695353352) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 8707746001783609655338) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854089) (lf 1080971123154092056) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446957) (lf 1144014369366474806) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 765703198936973324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 8707800054874742849596) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302683) (lf 139651063988320) (lf 1302683) (lf 1302683)) (node (lf 1126004373065121946) (lf 139646433427552) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1663131) (lf 8560145012202737745934) (lf 1663131) (lf 1663131)) (lf 17114833147)) (node (node (lf 127005338443943) (lf 774706003769131038) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893181639) (lf 116009885630506) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 1153025969217847332) (lf 16443547813) (lf 16443547813)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 900806794946347038) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 134154579509296) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1062940778772693030) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 918829986595995694) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 1044909887320358920) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127393965) (lf 1044938474622779440) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422724115) (lf 95668451147822) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 1144027563506122816) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 107756703318028) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 1153035866970128452) (lf 16577896691) (lf 16577896691))) (node (node (lf 794655) (lf 1080943082922737680) (lf 794655) (lf 794655)) (node (lf 34638307647519) (lf 116009617113100) (lf 34638307647519) (lf 34638307647519)) (node (lf 778271) (lf 1062930883168043028) (lf 778271) (lf 778271)) (lf 141304224719085))) (node (node (node (lf 4630618117) (lf 3506485) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 783718698434543656) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893214411) (lf 140751649865788) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388457) (lf 9003056034351061729318) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105904807) (lf 1135002771931267118) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750363153) (lf 9003056017858387312648) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058063) (lf 1099008059235991600) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954846693886673028) (lf 6442999872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577454263) (lf 8855355999663247949896) (lf 16577454263) (lf 16577454263)) (node (lf 5973385241) (lf 1071960072789655564) (lf 5973385241) (lf 5973385241)) (node (lf 138554908754132) (lf 1153055660595642472) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 6510092305) (lf 8855355968876922372112) (lf 6510092305) (lf 6510092305)) (node (lf 4362575921) (lf 134154579509260) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 1153049057888632852) (lf 1990887) (lf 1990887)) (lf 2089087))) (node (node (node (lf 13355786375) (lf 3457353) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 9371873823335123632168) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 140753864646772) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8560090984400371990570) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955783) (lf 3473791) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416622125) (lf 131948912312372) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080978823360118984) (lf 140747420631052) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372022478413690945710) (lf 1153051258925187122) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 927853686511222860) (lf 1253401) (lf 1253401)) (node (lf 12685041835) (lf 1080977167783559246) (lf 12685041835) (lf 12685041835)) (node (lf 1827037) (lf 1099005860212703244) (lf 1827037) (lf 1827037)) (lf 13872496543863466164312)) (node (node (lf 1026915284316102818) (lf 954846689523925016) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111478853765) (lf 1044957720103157796) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 936838887815643172) (lf 7315693605) (lf 7315693605)) (lf 17249059068))) (node (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723149) (lf 94564442964012) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644899552838074382) (lf 6125057697579801018376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623227781164) (lf 8707908131370195288106) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 26939175837705) (lf 86865915412510) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695639569) (lf 1144014369366736950) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704738771141) (lf 1062940778772611084) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 8781695117560772362300) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 499733) (lf 684626312492679184) (lf 499733) (lf 499733)) (node (lf 4362575925) (lf 122604673400840) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1153055654555844622) (lf 6510321749) (lf 6510321749)) (lf 17114816755)) (node (node (lf 127005875364007) (lf 86865713987614) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893165191) (lf 1004406082405629994) (lf 13893165191) (lf 13893165191)) (node (lf 7986815079) (lf 1153035864822644772) (lf 7986815079) (lf 7986815079)) (lf 3293453)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 927828391100006430) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013001) (lf 1044951123972915250) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642281) (lf 8707664934791293583398) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 61027123601455) (lf 1080959575597252654) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434569) (lf 8707664918298619166728) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368015970476) (lf 140750105313328) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013723795) (lf 10939531316) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950764785684) (lf 1135023662652096576) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2023635) (lf 130849266073612) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 1153052359644790852) (lf 16846315699) (lf 16846315699))) (node (node (lf 4362330129) (lf 927820693310537744) (lf 4362330129) (lf 4362330129)) (node (lf 12819292335) (lf 14160363532) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 8707664924895688933396) (lf 6510288977) (lf 6510288977)) (lf 141304224653501))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 9371729708147047514152) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 140752455188542) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461608) (lf 1153051258119880742) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365067) (lf 3506553) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746027) (lf 113254932676660) (lf 131404458746027) (lf 131404458746027)) (node (lf 101553901350691461298454544) (lf 1153055654153191432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191861423) (lf 140753863868464) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1677910023) (lf 10939727936) (lf 1677910023) (lf 1677910023)) (node (lf 135802505322663) (lf 954873078608461896) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 140750239547404) (lf 5973286937) (lf 5973286937)) (lf 2023543)) (node (node (lf 417827) (lf 1080943082923098128) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 950352989795991572) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 747687701318516772) (lf 1925315) (lf 1925315)) (lf 14093884496544365527102))) (node (node (node (lf 11208417415) (lf 3490125) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 1080956277599633448) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 74770012012552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 8560136020396645777450) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581174406) (lf 107212047908880) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189333009) (lf 131949449314356) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728595) (lf 846766893925957644) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 8560145037491505184828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876937) (lf 116561319559252) (lf 10268876937) (lf 10268876937)) (node (lf 16845873323) (lf 116556286394452) (lf 16845873323) (lf 16845873323)) (node (lf 1810587) (lf 140753461166092) (lf 1810587) (lf 1810587)) (lf 1693419988264484952)) (node (node (lf 1368103) (lf 954846690329395224) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 140751649669156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 140748494602276) (lf 15906709733) (lf 15906709733)) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884133) (lf 1144008871808335916) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 1153011673687425032) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639757) (lf 1153051258388316202) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44533509398541) (lf 86867861594142) (lf 44533509398541) (lf 44533509398541)) (node (lf 91882494582086001678942224) (lf 109957605818432) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406084) (lf 801734195516096524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363537) (lf 1153051259596275772) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302559) (lf 711647910256951312) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 950352988990685192) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 8707601874500905631764) (lf 6241820749) (lf 6241820749)) (lf 2056427)) (node (node (lf 8486285992611741450374) (lf 819742000042917918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1044951123436044330) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1153051257985663012) (lf 7986798631) (lf 7986798631)) (lf 3375389)))) (node (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 1080950779504492574) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 140752455090226) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 8560136018197622521894) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 909820593553129611) (lf 3342701) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61026049810471) (lf 9371846805035894243374) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 8560136001704948105224) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574799) (lf 140750642249776) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3556974613) (lf 109964249595968) (lf 3556974613) (lf 3556974613)) (node (lf 11437512784544503578646) (lf 138546787385408) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 1044932977064558604) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 1153049061915164752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 532505) (lf 79172890787856) (lf 532505) (lf 532505)) (node (lf 17114325167) (lf 122608163454988) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 1153024868632461332) (lf 876647) (lf 876647)) (lf 139104664395965))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498123) (lf 92365419708456) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535388872717) (lf 1099005866588143720) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992018976014504) (lf 846770192460939306) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96216999387271) (lf 3391869) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 138546787123252) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858316945) (lf 140747017928716) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773452463) (lf 8560226096787239862322) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671562903) (lf 139648916504640) (lf 10671562903) (lf 10671562903)) (node (lf 1491112) (lf 8855365009061525962828) (lf 1491112) (lf 1491112)) (node (lf 14564270233) (lf 1098986069003108364) (lf 14564270233) (lf 14564270233)) (lf 8523800679)) (node (node (lf 1466531) (lf 1080943083460100112) (lf 1466531) (lf 1466531)) (node (lf 55530505183301) (lf 140752454844436) (lf 55530505183301) (lf 55530505183301)) (node (lf 8929278100447367282850) (lf 1153012775078117412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140204310388927))) (node (node (node (lf 40134926016521) (lf 3490127) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055082509) (lf 94564442865708) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464516) (lf 1062924286097981448) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722662989) (lf 1153024870108856362) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1140973581) (lf 107212048171024) (lf 1140973581) (lf 1140973581)) (node (lf 35737416605737) (lf 954863182198341686) (lf 35737416605737) (lf 35737416605737)) (node (lf 1990867) (lf 1062939679260966924) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 8560172059089269456956) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972861642219094152) (lf 13087211616) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845791403) (lf 9298239993616737894484) (lf 16845791403) (lf 16845791403)) (node (lf 1728715) (lf 140747018207246) (lf 1728715) (lf 1728715)) (lf 8389615731)) (node (node (lf 88859811084653856798556166) (lf 756691605259616286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1044957720237375526) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 7674692301558441803812) (lf 16443613413) (lf 16443613413)) (lf 3178761))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (node (lf 129754989961386) (lf 954857687056285740) (lf 129754989961386) (lf 129754989961386)) (node (lf 131405532684431) (lf 765686706665242632) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 1044932977064558640) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5436219409) (lf 1080971124227833896) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 927853678659469376) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1044928579017981964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314385) (lf 1153029269497610302) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 999886538786652302) (lf 756683908678221840) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 1044951121154342920) (lf 16980091053) (lf 16980091053)) (node (lf 761933) (lf 765693303735009300) (lf 761933) (lf 761933)) (lf 14020088513050675216444)) (node (node (lf 26940786663461) (lf 954849988058808350) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 140751649718314) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 6567806593440074252326) (lf 15638257863) (lf 15638257863)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p27236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c4f250218b2a0f9c2619020a1071cec3ab5081818a29aa83fc65b0f513d4e2ca8f52a0fb1a0c83dc42f08b93d4e0688f5289d31364274507987c2101a42cc859119222b43ab47d9894e12b424d8a6914ce3d6453544f789ee06348394005800a21dc3ec50638eda418a27dc4db0b0a13ea83bc4330ad5418e1cf9062a0eb13343834fe18b263f82839ca6f031e13da838c15f02860cfa814c3e7205141be040810ca0db14840af486b910621aa835c8c910b1403e0de900ea0d30e4482544f7a0c213da831c59320c5419e28285030645419626c852d02461c8c2bd84eaa037136c80d4fe789b63f9a831c7cb0d6a1f12830cff9067d229645388a4a0bf161c34187a2a0bb161c3d1505b834a260a27bc9e7034e27921e6c3cd09ed1b363a486cd20453fa61d085931fd141660d389e6a0af16547f44f478b2a3d1a825c1d906450ab61568821919e229c41049cb8342272a7b8c753117f412c45f46cd8ee60e6c0b3905306ce1b347b85055a08e1d4a829c5950296059c0c35051885e15aa827c125003d413635a87d490cf15e4433504b918222ba433c75d0e721364296871f10cd412626c871f09d53fe62ca8ff89fc30e6c7f0486789d6219c43588c1110622bc46588c50e9e1ecc369877aa08f1894457504580ea01a400f50438e461d4a820c7391fed400e3ae90029067232441946bb8d7640f281fd00b115921be464886f0a1140f63a187470b7d13ee29e84fa907f210441f503b919e2176453885ca0731a0c265845ca06f1c843a94a2d8a5a160426c871f0efe05bc2754a2b9456069c51650358b2a0e847a350338a6a40c630a8756a05f14c42568598a05b137c2b5502b898a121a0e7c5dd039d20d645988349fdb3fb446350298d661202813c7710ede16fa812c4df0ede1c62811c5930ee60e843e45021818a120a80fc4db0b0613ea80ec4db09f5406e1e384f6a033175c349501789b613da440c88311013f5e32486ed1fad405635d86bf0b7d404e35386ad0b7d40460b280b702fd3fce7f98866a01f193c122500d90f2402e46488c6a013161c34187a8a00f0dd47f550058b1a1d041c387b4a00716343a083930f6940060f783389fff1d041c38ff69ffb0f9c2124ffb918222fa434c8c309d622cc4344ff98732052c7a34ff78b1a1d747f587b51feb22fc7f9c8c111953fc62fd87c090bf217c45f47f991821fe27f7c881110622da7f6c8c910713fae3ae877e9fd304fc7a341c7806a071a7f3c583078e13e27f2c063101b203445c87de8c13182c30485249fc719543634fe18ee61d243e14fcb83760cfc19985250c163f2a7efc23707013f762f284f50e693f6e3008fb09fb3176431b4fd78bae1a527eac32d067d3e5e7cb88049fa718047e944618c0e195423081fa9fa7014c0fd4fd18bca1cb27e7c5fb0d8d3f36049829d04653f2e02c81f69f932064401484990ee21227e3c3e908493f160fe833e9f871e741c04fc1829e0d027dfc5fd0b7d3ed63698fb48f5b1b4c3d64fbd87d6007a7ddc3b309ca0f0a7dcc21d1f3d004e0df801306113ede1a8856a9f6b190c3344fb38a7614927d8c5d70c6d3ebe01f84f502613d8601f8f609f5b05ac0b4801e8fd722ec3f54fab8b0e1e9a7d4c81d0fae289a7d3c5b50d8d3e9607082f29f47203445c8fa190460bca79dc5e30d25225e7c482fa88ab06e479d444f88aa113c2b5482b917220aa3d6c6430bda19a42d18897117222123d2c7a50aaa1eb27cfc6010c6d0f761da83dc9f3b01642924f9b9f2e22627ccc05303ed3e5e45d88249f2b179c44fc1b9039d1f6e3ed889e9f2722e4406469b8122110c34d82349f2306e402085e903a53e3e2e583b3005e110c1e287250cd920462fd86368faf1f5c408488d8b461f6c446447f876e015423f860507e53e36325864d0ad53e2e17a8f89901a22e44114f8790460bda7c2c7130e593e0e3c9872c9f030244126822e9eff203c40dc8bb10351fa640c87e89efb0ed402085e907b13dee3de87d29ef30ed402085e907b5206645c881888c30044122445b88c2154c22d4f77886611727bac53f08491fbe43b87ee908f22ac4234f73837201042f481d0900f22ac40348898fae22242d14f71812e1954122469b8cd6206445c88968d2f1a5c2d3869a944f06d4024829d03bd1ff646487fc941f176c31a40d78bc21e8a06ac0d50022035a506c0470be6077a4f1c09d0ad5277645888b3107918fe31f89dd141e185c50649e1916a213e453884e8c7f18fc4f1861513c118fe30c861b144d18f631f85a50c7931ce10381ff18e53dbe2c88f529edb0acc7b5c6550d913da65d08ba30a493d9e3bb87750b7d3d967a581871ec7059400f442787d20fac0fd4421884e143c2104f61876a13d42f283dc9ebf194c328856a9ebb21ec312c8c110cd188e312859b0c453d6e0b2809e90bf230443d47dd8fba217a7acc59107ce10bc25d84829eaf08dc1644f558eda08dc1bf83669ea70f9c2434f518ee61f127a7c76d0f553d3621784568d9b164c3a487730f920ae41b346cb8d9a16b436548618cae15aa1b1c845117621821b0c3630ad20d827a5c14502c6061a344c5d90c6919de33b86890b7d3d2633c868b0b7d3d1e0b381809e8b0ecc25684a707813d0e29c87529e83057c79fc07f067d3cf62dc85a71e7700f40ea4f39822a0c2279bc1b1038d) (ReplayFast.packedGroup 6 0x15c42c4887d10ee450c51591378ea61cec89b51438c2e1d628a0ca7114de29d452d8a7306f615cc4e585330e421f6443d8ffb031e1dfc4f2875d027e40d453b5131a262299a815c877109a40aa89fc2b91ed519c633e8670a27b1444291815ea25f159c22e512587c23ed2870c56f0a5212841de90e0a0e7030400f40cd830e032606480cd003d29b68978a6714de29b42b7852920e629a425083bd0b1221ec312913f09cd41ce8399125225e299c53786830b0e44f4245849520f629aa89ed12f14ce29bc536856f0a52162443e8877227a29b489fca730e46296a89dc61b210541ce8978a6714de272c89d848b095e12544c18a6b20e6063c03f89e5018a042a89dca75225e299c5378a6d0ade14a42c4887d10ee44ec89ed13914e544ee38f8a729e9b12f47a6513993961d643a9861b0e7628ac89bc33b14c944d60b9877ea2670c1438c50db8e82436a898c9cb067640c439d8a64a25f29bc892912da0e606944c1912b899a43a2894c5e907b9449e42e887ea24b29bc536856f0a5229c453987d910f618948328a5aa10b04fc842512387ce1342890d00b20d61d7434f87b30a0e11b288fc6490d2944761dd911b8e36405a88cc683098e0f1c22d511790ba233c3dc5115a0aa13aa889c58d02721d0443a88d10f6543f687e88cea223119c81d87b2a21f148c0c0510d8aca117a885c1e90e961832044c04b011144261d091078ee61f0a400c85d1001441633b843108ad440e2a587b2a20316fc21a86a9090143fe29c9098a1fb217423550fb8eba43e639c87b286bf0d7c2b5487189b2109421083df077621c431284e6a1ef006409450f58e721ed223ecf5f08fa10e2879c3e7090543c62198458a1df0f8423450ed8c3a43ae4398890a1d3020c0864147829a051a873c78d0ad5216634f885908cd43960c185230ad21f227aec56f0e463d72871c46d20761eda870c4e90c4a21ec2c446e588ce1b943eec7dd1151437e0a2801ea1bb1ce486dc75d0f6943660b3817ea1af17941ec50d5a08e139a39ac42f09011cbe39a85a90e5d3e5e79b8f9705f9434e2e48f36a1a315bc38f8f5d8b123d7427550cf828a0462866cf5f0d91221e0028886a197176c1ec502ba0561d3a834c0410bd20752815c507080140a63b387c09f9b42bc3e04fb58856119a7c0c03f07b13d96217848298e71a841c887b8941b11342b548c187ce107245dc037007613e245cc14d009f013c2924147828e007a34dc5cd0d3522ce2ca8f6491631d0483448ab898240a2453c5912055071e2ea81c69133160480348958b863ed2445c1b31f9911860de8460910708146394841841228322ccc1b51f01076e0d981da860306dc18041df8366077a0eec1b303b908ce0da8232845f06d41174235836a08d2118c1b504610f061d983c087870ecc1e143c587660f120e2c1b1038911a62c5846889d7136427544e789b2139a276c4d909d916262c485988f6b16343da417b8b1e05ea3dbc58d0f6d1ece2c687b288df162c237446d8b1611b2233c58b08cd11ae2c5846a906321044184875910621d23f1c8ab0fc521ce45d8872908b22ec422480591762012442c8bb1131205e45388168a1322cc2844877916622c2416c8b31059214e4608852906f20dc44a484b906e212a431c87710c51fd643b87f48fcb21dc3f245a39172168a3f9c8b90fe5168e44285a2910f222c2d14873910e168a284c8730a1121d643a850890e321c428450c98be607860d981e0a05f16248174f838bb23e0a80dc53b0b06406a863c13f03011ee62c687b89e871cec7a143cd8b0a0f327f8c5931fe1422629f90889ea713047a94fd383763f4a7ccc1bb1f31109e0dd84269edb181c7b64f518b263d420eac1b903a9074e0dc81d287af0ed41eb43db876a0f6a38cc4df0e310466270811883a306e40e841cd837207320fcc1bb03f107ee0dd81fa83ef06ec0fb41f5837607d20f9c1bb03e513fe26d84fe89f3136c27c44fd89b613f221cc3b908710f661da83d88907164424143f3876e0fca122c1bd048912162c884848903164424044878b22121a244c59109111f262c987c88f83164c3e047c58b261f12184c1bf06113ce60df8f38830b16540c2417f8b2a05fa0c0c59503011f0e2c987c28f8f164c3e350c58732414a812c74320493d2e2ca8f4aa18704f40af41878b2a061a860c3e90a4942fe7fc833ca17b0f9c2618424a17710ac22250b9a022007a85bc0c3216b059c1ce81838b2a060a81fd03f0ea542ce2d78636a16304e419143cd89b61ca41e64ff18e8e3fc2857c7290e4e404a338c671207942b62c883e70a4940462ca9010a157139460750a98cb6116a434c72510d1215e441885690d313642c0837b10d1429e43588c4a14b177431c48698efe048c4344755a08e1d52851c0b7017a007a850d0352109427e210841f0bb217fc31b50818102107a3ecc5890b3206940c787d90936260c84089e4a13b1cec3a9509b831e3fa44f250998e721d742c0837b0e423dc43bf5079892a41e24eec9dd0761073e0dc81cea12f046c80e50959fda0ec2849c5352123186c3ab508f8ed61da42df484d91662132846c67d0ce216fa845c4cd20dd422609f808102bd3d4e35b8f52a0b3063482c48c98eae22b4463c8c90b1a231c3da5087827e1654061810b02fe01a403a81631ec5272e4e58a6ea10b)) (q (ReplayFast.packedGroup 6 0x47ee04891f4a31f17248c791f894eb192430386f108ee29d28fcc02d1e6d47de2088f7ca3eb191c14682f723e7206c11951ef809247ba8f8c2b9048947be2f98f8985220bdc7c481dea3db166c2cf866a9097212c3f351eb81220a1c11951e98d4a1eda8f3c3e1092a11a259ac5af0d112cbe59a8b2f092a2cfa595c4a716552cb6248849716592cae24d84ad16552cd624784a1166947963248690a1a71abc1f684809b4f160c21784bd0cfe0f4422b4d9b848e36346cd8da704ee35d4665802d041a434a8f1c531092a16228f0c5310ae616223d6c5c30f59477e26287028f67126c34f91dd0f66140c2838589224e119a8eec8cf11a2217444084670a0216228edc53d00ea049c0af51d99a1637341368e909b6f193c2f182730d2921fe452887e98f316142c383dc98e317842f287a498df31c41068207042231ba638cc71041e080c63c4c719b6e31c28ebcdd704d2346a8eac5e70e6137868ea8de11a56097c74751d5a3aa344c12e8cdca3ab09a41318dd0a3a700dc046486da3a621b467c825519ad21b612d886ca3a734b46f182531cb10946128825704d2371a128cd0104a2337a095c009003204aa8e8c533094e453a664c6ed1f61005600a8017207900c60188035005a33226efc2b303e920c639188309b87377c694825f1d1921b61368dc281af161439480d7202d20c6832812310da20c418c4db5862236d26fbcdd719ca099c6fb4fef9fde1d5a6dbc2091b6d473e00c81308eab1c8c3aa51cd8bc6227a8e5c57f015205d28e4c5fd0e99471e2c2867d0e521e8a8e2c6332291470e2b88588a38315c42538588a37f15c425085888197033c065801ea1d743ac30f51bd807a010427c51bb8b4e1b228dcc3c722d9466e3d4919b0f4d46de29d9148a36b151c23351b38a96119a8d8c877206546be38991ad8bbe1cb28d5d017203a00fc09451a98aaa155c1b351a7846e09ea8d2c4cd0c6610928d1c1e70c1946862668f7c9e9718240fd48b39e9605240c388b30ace0fbc24141498a4205242418437003d121e24384850a42159c0c34fe78a763f9a8cfc64d087146762d68634a147460c851519b8ece19c47e651998bae08a2851d0a31ec7460c0c2818302923d8a8cbd03d0f8d465605c80bf003d01ae03b806b003d464e81386bb8f861aec3e25191a0d208a28c7c61f106e202a8c6c1fb0451462e0b38182a313144c2908422a30f1324210518587de0304241516d810645b28c1c163028a06028c0ca6f0781433e0b190cea2ff1d4c45f8782a2a715ec0919152a2fb08dc13f517b8c3e018c8bcc7e5112545de0b1856aa2eb11dc2685173885611aa86fc16906112d360a490de95572d343518aaa90eb21d43ab47558a5a1d54275482f8b6a1a5218bc4eb105e0c5a8b8cf251d860c446f7516f8cce1e028b6c633099a10828b5c685050545a68b4916d22d638fc1348cf4a2db092412f825d19f145ae12882531a1545a68b48dcd19a6095c6e05169a2d233441318dc2a2d309341258cd6a2cf16bc39851659d2a346412b8e48a2c700f48b0c5e703a9457e01f83dca01b031c08544158f7240342c4440d882a103429245ff8bfe17f4292515d8ade13aa8add04709d545660da8249038d455e128825d1c95231e4638588a2ab1c8c2bb9114a2a71cec88a5151877a13a2853d0a71fd540fe3ae903f0f69453e3a98fef9fde1622577c7390e762bba8a6c0090489452e11e85be90d714b438f8579222920be435882e9037206c412514987ce130421251438d661cd2463c8c710f104ce2c3868308ad04b6099800b02594506893846ca2731c7c3a951378d421ee2898c097003d44b60688488a24317b42d150a188ee134a84dc75d10d13cee3278f3aa10b0ee42b5507ba04e1f0282dc7390ea518c631586310b7d40ae32485be94ef1dcc1b24a75857e1b22539c24306cd29be425880a8d7b3a7c2728d928d731af435c85be94db407480b87a3024e299e2f083d894b70594065817e90b3185429a873908560f8442c49e58d3e1d7480591210f6e02b41c1818493970fcc29249838eaa139a45bc74f10eb21d445b49058bb21a24481c5af0e5911264828903139629b4224815302ae049c0928a6f031e279482d9011003e02f408144498892299c53789cb14da296c53985330b0a14f480e871b227229b452d8585139614f480e84f90bca29bc2248a730a6622d44278983210a057a224ca6f225a112252dca6f14ea272c5398a5b0a66426484d8a7694e31c443964a6b8d0619f41ec498394ce0eec27b8a6d0b0a112453789cb00ba01fc03d898307b212bc341840307c229ac534c4bd20f529963b987c88fb3147c212444994de15d427b8a7114e614cc3ec887d10ee112438d9137139511265378a710aea29cc29987d910fa21dc27b91312282272c536902b09ee0214537858514e215d453985330fb221ec29e9017228629a425383bb10fa21dc42988792016054c19d8a650e761d5c30784490cb61b4c8508a770fa61ecc3ad87a28893112422280a50856260c85e8a6aa28f0f9c240514394da29bc538857514e614cc3ec887d10ee13dc80d9130a057272c53691410b0a29c429e8a6f09f2407453983bb0e3614cc8a18a67095a1854815887d0aea40ba8a2c06f0282057a8a1ca6f14e245045368a730a6616144e5853d203a1c6c7f38a69094e) (ReplayFast.packedGroup 6 0xf9c981c08308494c060bc846a8b7b16f439652ff821a11dc08149038b4a240a97ec27d0dfa04325afcacd0e462d7a96bc5a525ad4bee2d885bb0e9a4a7a97cc5ff0c6912262d883b70b6e0ee424452f7821a040c97ac0c7099d44562969114a5e72f645df830f183d44a60209128a5e31bc43e04c7198e20f5a977c03d03a51bae33286eaa5db106431e52eb807a4b12974c74b0e8a3d22973c1f303ea015c30452e58cca0ba40538d1487d70fac7d9482f8b5220ba971c6151e3d432e20790caa5c307b419c52df8a5a412296ec4730ad54b6e2f181d2a54b15ac7af92a4a5b3175c31a92d78b5a1a42039c3eb00e6108a96ac5a70b6a1cb2969d2c923594b4602580868ef71ce43ae877aa59f1d243e352cd8a1a15aa965c1e305854b262d485b50d214776215848f0d4a47743dc51c3891e470a963c62520914b162f181d48ef71dec3a952c3818e3dba839c0bb20e54b060638108a57f08ec1b343798cce0de43be42cd83860b346e652bd8bce074a95dc5df0e554ae672f8e4b04ba372295bc6b7018e121295ac59107ce3eca959c23705894ac633a85bea55f199c0538446a55b123c58551238846448c21052ab8eba231a954c5e122bd4a9e2f3872ca54b1b0c21c49e38b261dcc4f18366959b1c7c3908acca54722ec0af52a186e21c843bf4b178d4645ca32fc7210cc21df232ec65f0cba21ca3bdc8bf0ef52ae658b87210e3e2ae258bcabf0e462c5a94fc3b709ba1492861c53d024a430a86ac52d21a94a7694e8ead0df63ac294ec6ff0dfa3aa294dcd590622349294cc5110a461d247a052978a1614640af52959a3213946625293a526099c1268e66a5273a7412d8e40823304f408c52918282016a92fc0bf07d6497a947c53f010241c2806c4c520193a5608486f70591362e7458e9509ca362a836c50f20d94a361f5805aa517109420f85db07b91e0e1cf8783209a2992944c53f02be021419f50438a5a410a033c4ab094e12444d8406580ca000403343bf8946197c1df84448ea31d442818758a50f1ce48f7c69f20771ee481d9172a1ab43543ac5151828201c40af50f3873a3d1a82ac4c321e527163b387c30d76144406b496d8afa0ef482a457782960e8c0c241af8b1a402c437854921e9066e2bb9150832f06bc0cb819b12e106be4e281af12d940c610391ee9ebb14c4818447d8aa611f2604c5331eb928d60c68c08946328c451a51eb849a47aa597cb2b165d2cb624d8b2c98e71d046395285828a05fa900c20b24014a0e29c9082a4df15bc9374cc98bf633226efc6071bbd22ae2c988aa838f06c40e34461856611821e6c53b07991ede34f91b30f6d409e3a38743204e404c3e24fb389b63eca82ac71f20aa139a940c49507c2119a93fc56b08fb026423e4f718e723dc47f5527d82ce16543b685870ad549ee03f8638a4eb132493a51d1876a16ec2d5853d0e5a405a244c6c70911383639d8c7b8ae24742637c4cd24e9220e6378e0d110636ec1058c7aa4f30704436826b04a10d661ac856aa4ef1d3429252738b2613741db894f8e9249ca099c4bd026525164a7848f094225124a7c94f092a250a099c3b5077204ca93ac3b5076e020429f841e9c1b31bc6478dd104023832939c1430a4949c60d088e28c974794348864b0f8149be29485889183130446051f18c1e1c023c1c39f220d1df63be85450f05434629990d0981b025c32a91f0864314e439d8139210622b4419832097972f2c937825d04d63032937cbc704ca2f4a936c99b160649ae2528af68d6306644b746ab8d621aac2df526988a23df24e6c1951399499e58d9265831e280a931c00700120362930c1bf037a0da27c4c0491f1121060d98840a4bf079402d4c2b809a021a5bcc51d0a1a057a5b9cb7316f12f2e6158c0504c22f2a92ec18d1449496e0cf81a7138941662ca9058a4b30cb492bc60103e949565158b8da4aa2e645cf825d1719495692a8bc704c62f2a92ac25f04d23012600cc1317660934600524d8bba08948fdc03903a1087e10f924c979f1f940304b81849a47ea53cc44314f12dce5b98b8104162f3a5b9c20d16e530260c4818f13a12de65e38b79041e3022929c60103f1494650081a11385493e4ff83bd13f14936300924b809a07e2924c6450465491e54a9245831e27a2921cb1f17bb063c5034b7384222dca5e0c05303e52dd65ba8bdd16f208045e34b7596ea07fc1028b7296eb2dd41058bc097bf190c3354a4f809a07da526c04d03e5206e40d82f8946f28dc5268bc1041a2f7a526c20703fe2f3a51bcbc71812080c5ee4a318b22164c5188a370b22164c51886a3149d28c6350869f146128d62c8859314b228d43528a4ca48310ec267523f8a622bd291ec18d2477069c0d18978a46f165491b52398aba156c1b25237831a069c4ef5235831e2c72902c2b1240948ce023921ea463181c0fb522f834a28020f0c04703c148b62c987d2a457012c06c52298c8e08ca913c6d90bda187a912c4f522bd488e19683aaa4430124153921f8bea077a90ec18f1641486e32391f2a43319ec2df5217831225da90ac5f303bd484e30f9211906e2052907c093051647ce8f982f2a41b28fc905c18f13b548263038f98a40f03cc8fd52058b22165404b805301b1480e04b82b10489480612491ff804e3cda8fec05900a6120a8c7c5ed231d))) (q (q (ReplayFast.packedGroup 6 0x2a362508a8c8dd717841ee42e385c61baa86ac53d228a13e41e9801ea15301fc97b504b898a4b7a824c4f921ae40727abc3971ead232639c88c8a08f161c347934a9ee300f40e64983803e3eb42b58099020925b62c284db0b261db47d6801f0ad60264081486b810221aa1e7c53f024e0f3a45bc4cd25bd21fe0a18749073621c453285930eda136c2c2853d24e614947d6860507e611e42b54871837e06ec19c486b8282497a234c103021a02b4245846890cf21fc374477f8e4e44ca3a7c205246505360a692e08b1f185c17686e889b306fc0de836087971c9c9a443c9899204321bcc61722b61d42166c18d059a063c58f42cd831a163c1bc82cd09b21c7c2968a350792063c58d874f15c204ec39d83cb097e13245848af707c2185445b43cb8a5a1c7c2bc83cb15ee18543bf43cb8a5a1c7c2bc80810a7e0f2a3a7c18d0792063c58d87d5059a163c55d812310ce411a32fc33b147e139c55d43c9831a0de4166818f0792400c2658a350e3e2aec8328625115e4d1c96f8a3e87930de42658a35059a14b438f8579031a163c040853f0792063c570813b0e760f2e438860f0e9e197c457811b258d0f2651a853f01020de493a84cb059a14b438f857909c606340a1815f0e5e046c43590490e72189445787510c1e10841e483cb0262007408a818f164240949ae477f8e9e260c45783bb0c4a3fec854904902de1df2166c18d146a0b342dec18f16210b361bc818d0b1e160c16685bd0b023dc44b68535031e2aec5708b1b0e420dec09d873b213a18548bf88af0cb63fec3bf854910ea0f849a58b089ee316041bc85bd059a1f540c6896d0a6a063c55d872106f63dc4823cfe1164116f626485bc859b0de40c6858f09960b342de858112da14d40c78abb15c21c841bd909902761cec84e8b21115a22bc7fd877f0a9221bc1ef83e122862c222decfe7024e16f2166c3790996160c8e8818d02ee050c19d91db0b0216f48018535208e063c4968abb147e0dec7b88b210e924d0c3c18449070207341668a94a08f1c840c78aba8ef71a1c14145bda036461c3bd85d90b79400e0c6896d831e2bda434c591085e369c8698f670ad646147d6477b8a7a160c7f383c70102049420f8fbd08664d5232fd06d21aa107a273d065208e4c7a201c3e1091a100a1bcc18d06f2063c5818b1109ce2c6c330865f15c21cec296871f0b0245fc0b7886a8cbf2c6c296877b1575139e1bc818d031e2c44296871f09b21604581818913a2163c2738ae102761cec32f84cd010214fc438860f0e9e260c45683bb10de0f7c20f465f8e762c442968b0312da2bda273c18d031227449b2852d0e3e16040c6818913a20ef42738625115e2aec43493470eba28fc590807f264a04321bcc189031a063c4e88b0315760dec39083790faa2c6c32f88bd118641ac8058877263e28fc19d8ae1200642743a88b210a024c14584849108564c242338a950d3a0e7c7a84379831a063c55d872106f616040c489d10a7a2c0c2c7936915c204ec39d936d115a22bc419900b1ff6400c1bc877f164211242a4904b147e01fc9b8936b10dd4dc61ef937116120f848d28af6a6e31314086504b95c207f48258a95073e1ad43c182370e8e0b149b7c2c903f3014c0fc536d8e4242749b5c53526c94da6390837b0b0206340c489d10a7a136c0a1833b147e4da445688af20d63fec7f5877f1642152c2c9874907361e0c2928a65152a0f7c34e86b3161202c423753698e424d1c9b25367a186007a9b2d08b15ed412e09d838f20954d8e2f085df202d4d86390909c8fbb02c435187dca6bf14e439d88749ecb12fc7b24395872a2a329aec7490736404c53252df80fe04327f9d0dd1fe64b7a9adc88123c54d661e98458a6af122c374535589920f1c22c53538212043405c804b003d44ee29a913aa6a3132c086534f8996116a826c749074a41329a6c4cb02114d2e21784bf08b943561dd90d4a27314b489c43cf879e22ec8de8042a24b12348925349a02a4c6a96fc57925bd4d1e30d8750a30f0f1c0409186a68b14542b553438996160c343845d0212116c0868431086610bc02583d101b240f43c148bf8ea222fc3be534193ba1d4299fd01b078e0204264909ea0ef3eb483b533d9f5a15aa99dc4310486196299cc573266f14cc8a753259fc24c943ea53358d6a4c6a3eec6e90fba11b2970c74925c13f4627c8fd120394cce2668708a66308dc13e47598c2a14d443b87590a0e40ca997c11506d54cb63778a64a6571acc991437186e2197a994c14107d54c9e68d8c9501ba357a8e2c085238943063a590c0a64b1f3c37b93238e920e6c53243d78bc20f5a75dc3e709864a2a410cebb1b460c3c6f342ab90420aaa4c1c52d13054c860f18228a63f185c3a8531d86ce4c1e32b8438a23b3d9c2b54b5f8d3a4c6a56cc61525052a16390871f15092b365af8acd15b13ef61db8fbca11f423c983475990ee21343ac911d08014c6e3a483a50f911116215849108894c663198702a62f09246f253158bae18d2989c841008e3f92826c7c3209a1f22988c72920394c3e394868b0f551dee58f87d50afa1c843308fe10ef62c82986c7cb1fc119f6394867d0f553dbe2618f6ea617185425186e8a61312440588b1690031244058817b10022c5a983c7a90f4e1c9c7a453058c1e185457b84c30a76) (ReplayFast.packedGroup 6 0x164421784bd21a605ea202c59120a10f4e1e984f887c7164421784bd21a63d3433f867302750b8e21784bb228d0b361cf86ba854f1644869813a82f7369c88e413b8b7e3d9c81640c1885e22aa05dc2cd031a28d406082e30176017403f818f1576055c51f861b02762c440b0c72302c104ee51f861b125a24c41fa85870a7a407c27c871b0e4e1ca41dd813b07be0f8458484bf085e1cd435c817b0fa618f4963417b8b0e40e209dc5350ea2278420240bb85c614d40c6818f157602ec58887230276454c570413b8eb604ea0b0d0650c4a22bc3a8413b831a063c55d80bb16221c8c2228b1b09ce28fa05dc2e3146a03040c6818f088a2c6c30a892d12620b342c390c302c202ec19d8ae102761cec81988ad116a1ff441988a50eda0f8c0938407152a0e3c0bd8323015a0a9c148935702090f8e29e833b09b613e47a0914521aa0f4c28e9076817728d429e9071024e06340c780c1125a24c486183e301762c221f1c18d146a063c498892d088a2c6c17186150a7a430c51f9071024e0f8424b83e3080e2a5205dc4bf085e461400f80bb02091d6e19d8a348cbf12b48a14445a6a20302203d19502050f8e16c87dc85c7063417183e3031e2aec5708b1107cb1c8c296915287c745541718a35031a063c55d865f16350efe24d8af285c728d4060818d059a14f417183bf2006020493a84c920360f1c84f871b083e18ac1f3892d1266246c49285330e76126c2ba914e877f0b8c51a853d01820cec99f900285c70304171900323720cfa171c18d146a0304166858709961a0c0a191db0a7a400c04083c72186107c22b84331f7a08fe0c7892c818306340c78b030182063c11f818d15762b84588873b12d903060c780c1047e28d40c68abb16221c8c8328625115e4d1c19d8a3e847f063c0c68b0305c6063c060853507ea08fc166818d146a14f42c2892b125e2c6c57081610afe1854251813b0e761d5c3ac88ad0ffe233442a88a31066101c54a844516420e4c46481af0f720c8c2a587650ec60f941f183bf10e6203c7e2921e888b1d6c19f44078e7614d430a8757115a20cc09d838f02f60c8c14882a726150b8e0c780c10a6a0fd411f82cd031a28d429e858515c2058409d873b080e2c841c9876d088a22b43fb909d0e36405c80e803f14d6046c17187aa888b14d492f4407831a063c1668161047e2b844968931018214d41fa8a350a7a16143b384450f9629b494c86710e36046c3d4909d115e1fe4171423f831a063c58182cd0b0a28d429e814323b603041fa904902360cec0c6818f157608fc20383f50c7a050c29e858509b624c44968a3f16421f4c58d861b02c2128c42c8759188a2c243fd82e308021db43d387a908921c9c9748f490dcb0fb42924407847e28d416685850a7a050c8ed80c107ea412408d8535067606340c78abb147e2c840b08739212222bc3b687f905c619f40e9840122d61122200c37723950b8e1b6837f2396112211fc2cd0b0a28d40a1853d01820fd429a91db067606340c784db0b261d9c3a49273125a28fc29286e507be111458d84a30eb2216c4518b5f05c62c2422483ef07da200445a884f080e100402e83bb2186405c00f87270e5210dc7a485bf0d7208fc32c4801894628fc29e875911460b8c224892d07ea136c9a3871b202e40747c883d9024a178400f84370ad6026c13e44458ece14f42c284448eb7418c85446e58ece14f42c283f50c2a186c47d8a41088b1f2c7e68a6c81830634400818f16062c8455d873920aa06340c78b030afe05844008b210e7228d457b853f010224b449882cd02ee136c2c290c3079e1b94570813b07261db484587d3163647444568851088a140419f80c10eb62c242c884c313063c0443583aa8eb71a7c88b8fb4818314fc040892d1262122c2488b090b2242f44c181410182087494644458b0a420c84e8757147e1c6c98290170f462c241dd865b08891b9651a818d031e2bdc1668585079a136c4008b210e7214fc0408b0302860cec51f93010a0245fc3e98b1b25ee185c58484910d3e10ac37291110cb619943ad87a906fe1122980ca35031a063c57b8143067628fc16683cd09b6200459087390a7e020458191551636185c3ab88ad20d6402c97b8b0909221a7c21593010f714bde2c890bd23bb17fc31b5155946a06340c79364a2374b7c19f4fb38ae24772400c18d031e2c0c57b8abb1f662b8439d880120ab2c444b6c52d22a920060c682cd146a2c0c7d9908b16362b840b080810b0a430c1e683cf223625b409d859310d62a541c788011612030482a814107d610d400a496d925a24c44b6511b867e3ece51a818d15762c0c97b8b1b1f66197e58887230cbd3ece0c68a35067628fc29f81430e920b343b3859309b616147d990ad07be2c245af885b10ee41bc98f840922352d7e24893091f6a2d7c54a43798a6615bc3918378a687129c95651558246455297bd30d0599471e8938588a15f1d9c3e591c7215e4b868129012a58f35440b68daea4bf1ff480581af02f61ee41ef83e1015a1a744538b08a3a31ff4805817b0f7202b434e869f1ede2c22841c617210545fe8458a34a0030e5c80050098ece1f2c80451058ece1f2c8e390268793020c1e4462b8b0e1324041901b078e1c9c210862b220a18c28add01d09fe14ec7be5027a04e1f0a8a1c4951615)) (q (ReplayFast.packedGroup 6 0x41e62989078a70f01e408653858c9e480a587cb0f0d462a729c1c585202d4ac634092b09f7717141fe8fbaa703088495e537f8c2e4dfa046c03901194dfe24d8feea6fb161c2025141a3c60f848a0523b89361a7c91d537b8a7a40447fc81671e824544827537987223eca8d9c8cf10ba449287cc3e1092e1a7c8d990f8979f008c5e74b5d82462d729bbc6cb1d692d762bd8b5ca6eb159c22b5373a25208a2541c449034e2a0a9b8c13f21e5398606890b49acf1d043dc4d5b9ab60a2c14a8e609ab7359c1448d5aa6db46f48b04ff79f3a3fda8bbc4e122ed2186430836a9f571c4c79c48b1827222c2417c7691f5620ba57cc02915f105ee2c1817aa6d713048a3475582461d529b4d1cd1f2a1e923aac57b0ea9466e2c2876723354d962eb86ed0d250a7614e8049144e02cc3fa8812a6bb14f480b5213841217cc1fe80290b9a25b4420866524253eee0198fbaa6af055c1a253558076299a9a5c43f01e226924eac44309ca27529a2c6850f5129be2ea83c310cb29bc0e3419b90ca066a99fcb4d0a4911a61f0842b08d14abe1f0849908d9438e35290e2a4df10ac957523ba47649ba283c54b0a0d4ce63a0930a918f14cc24a88c723ce41ac42e8879119e16242a290f4918f14cc39c854b0a86231a81fc71f0e7240fa8b7c58106fa45ba985d1e30d4a4c2643c906b2016440e8819280a60b161c34787a890cb21948359124a603059c2b5435f86ba0d7a97bc39d03094bc62c2856aa5bb17fc31c5155827e40448aa9044a58f194c21c52bf88ee1b2a8eec5dd23b94a964bd81a514652be62e38af8a547059c3b983a106cd000e2fa8647053e000a445cf931032289c2cf888a8c3b077c908861ca22b32d479683fd1e2d370639c87b898cb175c3484b698b060f1c22b4b5d8e7228a22bcc5790e3e410256bd16904f21122514c723222928760df81bd06d5286e09f817e929f026406940e581ca28a43928a1a81cb1c843918a1c81bf039406f8c568283164c4a7404f8282013a566c25b1b812ae655c8b27162a1c9455e4aa998ca03b465c4a85959a2da456b872516b92156542885515514a362c987bb2549410e39c9042a50f05f496e5285803e3eb495f52758d52451a4e5c069010205544e55253843a494a7e5d2e706623f2a939c5cf04da47e24dac13f21b126664da8998a4d700dc0984c35986a4b9c7124f5582ce3d52283c50708dd3d561ce8f54a4bf01640fb49b5834e26d291dd02d10f11ea63b6837f0f5122ee45d90488303052c0c04fa99f52222a917c7bd05821b2a90fc2b10c023e621edc5db07b547be1238694846b02443228234a3b31a1c22d51d1a1b20eaa8e5d26b133521b6436818d0316063c4cd486da47648bc4bb425190da0944137825919a146e636a8bde8007077c0018232a2ff15a40c3507b8d6640f483d517d8bb618ea8aec53f1f7a007c038841e94ab29540d38a42a0ab03142629054a2ab04048a9c16302fd45460a080bd02fd43c6040853f0b060f1c7f384c9079e107c09290f11f7925c624891ee92df25bc4b881a313a125be0d281a712dd2cde57a81a7166d453e100820b1c251ac689184d4832f065c4e186b113a1450e65183fd1dc544e61f48422a26f17643964f318db21b7c798511d80124472899c491250d3ec696b8fb0a23b025c4c151178c1e1d5a7f7c5331fdd20ae390873b2671168697381f50c022dca180cf93105607842d083009097171c1fe806510960f02873d2db04fe073286ac8c310ee44e2782ce991c4a081c10281ff1e0a329c6f3909f807242462ee81d2a10b138426d8130a0ef1e8487346d7a0ee3ab436b8ea6a0ef1b6c36c8f1ea0c714f409392a2a0ab04fc808817f0216058c8225051808a008c06e806292db171c42083c1108a203a135c26b12d9307648d8c1ca073030c862502da0d6402c235501f841a47e2801c08f015535ce024829103bd33660268217011900c60188d73198200cc66c4d73805600bc6b9426b84d6400c12e825f1a59400e1358d1504d24762135c26b04da0984685496da00625b4669826f23b125b6132896ca007374c66f82631bc53fde30489ca9f9b0dfc8be4129822604a27e2c4db09be1cca7a6c38b226d369e3a487c888d711b4235850722051f063b987c099af1764481863a96bf2aec0c789ee94db0cb45364b178046170c2218af987fa0f02544c273258929b615d821503e5014602880550a4a056c1a044b181b61ff457b84b11635140e2818ff68caf195c1224a6b89222c5a23ec56708f91fee294915c82d305a43fd452b8e8a44ca0cdc52b03351cd629f91508d37058c94241498b0a29b20a2c145029106d60da869a87c71c1c2288700854f10bc3b692610d0612f439a83e30f5617941534a658d0e131c22e49e1873e29924c1c27f25b609e24b6c26719ad24be8b192eb0f5524ae3ae87809237138426f83088cbf090404f43bf877e197c57c43bf895a0efa39ac7770d52164421784bd268a1cd247dc749074a21c49a448ab8c5a22aa464c773266922be28983389157189c2df4873815a479a435c7290f552166219809e90ab1c8c544485189ba4212427c2571c95200640391f88ffb1ff44c984b315f11ffe37e92f08ffb12bc256899c8ff70c0c08c47f7818e1f7625f8765885e12123adc68f0f55139e0f29290888b07bc162417b89b6) (ReplayFast.packedGroup 6 0x44426d8311062a2fac5db8949123504465f3821f14560ebc2e981c510063e4c29785f717ee089c10e8b7717b6011c2fc831b0222076c1478bf08bf31464285815f068117de2e98be7043e071440587db17fe0c041d78a830f2e2fe436f88950cde2fec5c9844117ea1bdc530452f838a202c41b87db10121f945158bff06022a0c3cb8bf90892136c08d8a5d14be2e4c016852f0dbe19a4337859f21c2187a297cbf7044e08745bb8bdb01de011c0d68060843f112410681ff04162fdc5ed8b77043e0cb41d68bf0875f136c1d787250e4229fa1d7ca630e3e2972180cbed04ba0ebc22441119f2628ac5b584d709b60c6c19d832503c2272452e8a6317d617e42fb852f0602044443a44dd89be13742eb902a9f8b011407380629e771e7479d44b58a164b321b1c3c106c612d27dfc8130fea02d27bfc24b1a5909667bf8fbf19ea09646854fbf84de096c71f4f7f9a2a391c12b8e909b8f3dfc12f8267049a371a7bfccd119be09246804cd1849e09846684f5f84be099c5e84f3b8bbe3f12790c53f010a3ff26dccdb91a823c3c2208f149bd70fec9a5447b8b22145423d856a9b7336e4790843f1aa936e621e84431a9136d62ec873086b71f5c44d42338c8e0a7c9198f7f04650d661ad835881e3008c078806299b31d147df4a7794ee27440ce899a94ef067c4b74a6fa52a343a488c16714ed243648881a712190f0e1fe83c2859b1dcc166496d805225b2425c02910950a9e2c382a6926b00d449a48e181f62382471c57d11c5139e03784e693c700d4537496984be407a0dac25b03690f162ea83c4924f093c493495f84e63cea4adc64926c9256621a927492af00e466c4951843a49624a6c70f226d1dfe3ba877e829b0e940a644898912003a23ec55f08f9252e01c9380813b02749834657813a195a099c133001d252619d812c854f04cc15341af8e7206ba0a4c53d0291251e0b589e2836b19140da4945810646923bfc7450efd250e3a590008cfb161433e43c5806a0f1249ec13f23b6428a295c7750a5524d62ea9181038d24a615f9208924f0a2c049924892470d447af491f861e0c4c6fd43d38b060f4a35ec6bd1d6d245648a891f1b9e081c6f5491f840607fc75049159c56382c1068db891d336d46bc48e7891e26ca00dc1bd0012006c04b8f6291cb173c8ff48e3892649ba03ec53f00fa057a470c0f901da3442437c3151d6d214651a925b24a11cae2d490b2801f003c0c6818f1261149e05d886c801f003c29388e5033e24c2293c72b21aa04fc007859512be249c1dc84dd1262259c39c8ff926e2415c97d89110706149c29e853f010e1a944ab8949119e40fc42e8963224a2542395cfe921a916de42d88cd21f115b62a58a2c83071cec09c886e801f43542ca8183001e069c938813f0a7a3fe497d446d8b0a2552007c95f0ada003c2dd85ab12aa1cac0c187cf034e24a449e871f08da24340d0937111c515b60c1885088db249c2db85b108d9003e0d3800e88db0a1435286cf1e69021e352838b0f71003e493895f0306021c42885bb0b561cac3e7800f0a2616dc2d88929127a1c7c87986cf121a1a9479a408792be14cc49383b909ba49f40d38086801f003c4af8927034e14cc043c9231252470c43d862520ca2452007c56d0306257c49383b90b7613742d5927d0f9e1cac0078851034e24a449e891f0e3e1d7424a91e321a221ec7fd91351ab1003e23683b909ba49f42b6818312be14cc493800f0916131c2c4887b1ff6021c428c1a71281021e34f893512b2401c4b4400f88da060c2ca8927076a003c1db8017083a107c7fc92fb027e238434f8851216e021c31988e712692386474894090a31a94486819f11c111b64af83b909ba49f40c1856d076a003c2db83b70b62005c23688510d8a1b3c263841d083e18cc85b9395010d21462dd85ab0e561f3c29983b5076e3cd44ad873910a2233446888771102162424591170839214687d81a7127911b62dd895f0b560ee426e927d0e56060c3e7856d124e11b479a895b0e72214498491e290a3252c4a3446d92be060c2b68533124e0ed42db85b10d8a1b3c1ce846d10a21bb422d446d8916162443c906b231602b4236902d07c22532428c39d23160e741dc84dd24fa1f3c15c91a90e121a1c1c0418382ce0ed41db801b002e0e843b988510ada45cc81a81830a26148c056910920461e0c3ea869d0dee034c37986ef083a4d3c4af8533128625148e353a58742059c8878782a2e70ee426e927d22e6069c49151738742462c493895f0a66470c43c906b091e02b48b9869d27334e648114943924e25148b9846d07c2250a9d1d1092733148c81a50d5a73223e244cc71f0e72435444c53a186ea3ffa4a8d27d12a14e7e43c90c5273b02b4816539b8102108a3d9c6f10dde35240708ea68ae315c4215875d0f65440e3a0869f22054e660d388f092bf257c0d38938a72f1a3c7e653958036005c4da937101a525ae0d2899892b7256c38f896a92b3256438f896892971c7c4a5539384464bba9c8c1a313313d7639d8f5ca24f47048939124a6bf04e49af48e7833e239a474c19f11d14e3e72f8e97049e3bda8ecc4cb23b149e626e83b70a7a0502128d27904a14e362b487a292ab1db4428492792aa069c493538b8a7a13e2428c59502ce214284fc225213d4e262b0855b0a49)))) (q (q (q (ReplayFast.packedGroup 6 0x9341258b9e84b309645f38beb049a3dfa5f5cbe71cb2098c6804be784ca099c1278cf897bf136c9784bcd839a00e4081478d8f3a1e345e64bdb898a120a5e6c71921192f0e29e8bb4976f130c83741939b8e064a5dac58520d24db49c14b938b0a13fa5bfcd7f04ce330a5bbce491a0a099c73a4b6b96d6093412d8d8e96d733141278ccc962f4db480b4acd8492097c68342539bae392c1298d1a958b19243768fce8327064c54fca9f04da2b3254fccd304aa33d22f7c0910bde49ca541c009239d29fe6728dd7049a372253dc039039929e66fb826104be3552531c5dd0c6d1afe35f874713c11dbe3b7870f0f9129862eb92dc94bb16bc7d349758eda1d6e2c3875a8b6f16dc4ba81a513bd16de0c5818f12fd06ae29f90bc83531ce48d885b6832f1dcc1b541939b8e374c72382531a2906460cb8193035206ac0c88a008353065c0d4819294b3147c288939a94af091432b816b0ad5044e089813093b3067c4ec4a53a4fe061a528c585262125be16a83b08327065c90b81ad032625e2488c96f034229da069c3a11221012e15c804b08ee04040694a118da62f7a4f5c5cd005e0f02069c09701a50e261c4838b071a27aa1c4ca9f07122842406c061101a48ca107c5c9041e3cda119c209053e2882100c0910402094c1194a49831e27e2522c5930b221b2a510c023262527562c184049393003c36491930d8926fe2f1827708a9263e158810292e746f414147718ede1dc480a919692db06ec0de82c492a31dbc3b89013232d0c5e091831692931a1c22e491b82ae040a08fc123023e273a44ec00921ed22560a18ff70671218e0c78a0490b704fc8a890b89097176c2ec90168c3b01242f982910c391d3e0c6874e8fd341140af47b18a7a3f423a7c1a714411bae2f191988cdf0cec7e540cd873a033226ec29309b918e60708f888c47099c61445f98daa190c221866a8bef17dc106820b16fd17de5b88211179917c610383ae8bdf3f2492443d789b6145428586eb07ae00ec212456f88ee1bdc917452f8c0e0af40fd4509842e293a26ec5f503b907163f480aa825f0a3490d4121851a48a2088c1111786048484f81111786048401c8be70abe137c26d84e10aa22fdc0978bf31726252c5fe830104422edc96d84e517f2117c2218a49158a081c1898bdb17d60c9c184412f89b604445e18f790242104489484dd0abe154422e827720d1048626e8be702222f0c2af84df09b615445bb8121029e04bc5fb8509042209dc5c98bf901de1b7c0e28bf322523de422e84c7099247544df898f13321c8c5fe41c58886212a097c111178613745bb8be70abe136c2a885dd038a088c26b8bfd039e3e449778007172609dc5f9845f176e2fe422184e514922b14102831317b62fac1939252824304445e184dd0abe136c2a881210bba07141118bfd039e3e449778b9304ee2fcc22f8bb717f2110c27289d5023e2b12090c111178613745bb8be717ee08445c980ef0a12091c13b8bf90b861b7c0908bf307fa2c5c2218849113a224c8f6861e824304445e1855f09b613842a891291ef2010422e812f098e13245db8973131e04844cc450997ee04445e184dd16ee1454285906917e6108c1fe852f1e764bac5fe8509176d14be5f98b9317ce157c2a88bf908be099c53c450996ee04445e1906917e60ff45f3821109b613947dd8a4514f6210c10a8f9315ea2f6c167884089bb158c2b084df09c20d9c1b483250611135e111909087b7086c61543af8be635ca0edc03b0dd504de2e482030be6187a088c11106022edc0b68b9282232f9c5bb80270222091c10583af1006202c4028f93106e20940ed8bf501fa04dc5fd86db096e0bdc5ed8285052e2fc44a88bf70b920ffc913413796ee076c5fa80fd004e082c1d78805104a202c41b880910c61f94088824716d6135c1ed8bf70dc60ffc09b82fd035a01921edcb7703b62fd407e802704160ebc40487e509b617ec28484dd037600345ed804700c60fd41fd83db17e5142608881c104f9076e5bb802704160ebc40487e510063e4c2fb83f50a5e2fdc284856f176a0114073806103b617bc5ed41db829e0a440ed831b068115be5bb85f70a5e2fdc28486f50bf60fd4013820b075e20243f28111038211dc2f884d317b6036c023827d00c2067c0d0892d09b914265bb85f70a5e2fdc1fa802704160ebc4018f9317f612dc2848bdb01ce08743008bb5097215bc36a8bf88bef2ddc013820b075e20243f2811103823f145da8b9304fa03bc031804717b617dc5fb85d70df63ee22b7cbf709162ddc013820b075e200c7c9856109b62fec25b8bdb17fe0874300805324a607dc37f8a51065a4c6c5298a5914ae15bc5f887b11fdd17de5f38111048e07045c9827d14ea2fec36c918e8a5f04440e0852f04f917c610e89288bdf1bd410e863c8a13009c10583af100a20944018f930222091c25b8bdb043a180425c8bf90daa0bdc14282991f322ed225cc5d70df618e225bc2930e9d04de07e820b004e172437183ff1f8a187c31184b700c6019425c85ed0be217bc29c842b026e142442d846e8a5f136c1fa83fd17e611441eb43af8222091c79b85d30b922ff40e28bf68603136c270926a843f0ff44b641c589be136c6da411189b62f9c180811117fa2ffc3c9872e82232f9c088825f172504465f3821f1456) (ReplayFast.packedGroup 6 0x11f62ac847c986b30dc61a4f778b224a1a782c1fd1e09060e29c81829edf14c4893429d81260a72417c82f0f493c8614c87e88e8b1d2c3a247b18e261ec23a2c51f0e8a4402634c0e118d12da636f8ef0929f0b1c4a782ca96cf0ea435d4b658d4a46cc04341978ee60e7c0cb8fdf06c92d8e4258634969704940b44b158d4a2c524ecc683098e2b445b445bba19e16ea3a7c4cb1eed1aa63008b7489db13b43a744358d5208f421a46e58b221d2c372495d8b0a131483e4677898225641e685be89db3fe40d386770e9e45ec3d789d909da14f42ca813f02ce404452892fb22a2476c092801f034e2572568c4331fce0f1c263812522b91fa62158ad089db13b45a545bb827e40443f445ab8b5616ec8324b518f96466a337c1430cde0ce2528c13f1e811dc63b3858514a20f2c80e46bb8ee21aea43fc4db0a7a05043a48143215a0fbe1f7887e968b1f4c9bb4b41a0e63dba59dc24315592526265894895db08dc86a4ad1891a43ba1e9c12707a52ab61b090df06cd2a0615986ce943b0e740688b41090526e62c093a092eb059c1ce8a1d0199234e81290148193049409380c8907f04fc808859502ce1db472e91510ad63c8421c4119824a0462281c483001d14060079194884f01fc4a2916d0c66109a276c1a70e9e2b4489b8b67155a0e2c2818b6506de048c142857b034627648c08ff9137204fc8e88aed1cba02b43a0807716a22d8c35280871196233c469862510ba20fc4b783b114aa0b3c540837f16760eec27684e90e3614044ba917f08dd2cee8b691d9167644945a24aad834e2ab43a7839d2303415c4ec517f88562d128bdd137034e2d9a8b9c53f238945963428fcc871b0e2c1c689eca2a70e1c1c689f6a25b0e2c1c38a8aa0cb1aac1dc912d001d296e05489ac809f04fc2ca8a5b019e013c00f42eb85d60b6c5194fed950e2b2435290648a0f0e2c35280870a0e47a27e8c47b0a493d6e1d88fed010d01de1c582dd1fa101ae0818f5b00ee01ac5a69152809f40b40274fd19fa20ec28abc5250c12497a853c0d1203d06061d181808a070dd42bd87250a06426a275d0a709d544de89b874e8cef068c4dc43d58b0e19dc1ea8456a26f3fa44ec51358c664cca884c68d243143569b792b28e8f442486a87471ed5445e2f08420a227220c7bf51118f2e1f52859c749074e3aea811d0b3204543e65fc8e969d771f1c75d87c8a1ef40a433c903ca1ab0e847a847c58f8e1f14291917ea1734424859c3a10a460612846c3a12107059c1b549d9834e2762213c42726e541e61d38850a0cb2b24561819b158d409e2d79026a02b1b0c0079014a05b158c0bf502b8aae05fa813c5b50d911f7606287dc9ecb03147b250138c321ba2800c5631f952d5e3519280819f296c067801e96ab1f2c9d14aa195422c4e58981a716a92c5605792ae95432a8458a8b4b834e2d5a550cb4b034e2d2c9c88b4b20022a8c16e818d1432067c4da8fe9018a1f4c3658aa11d69016e05e805aa0032d2c0cf90012025407e09f92f6a027069c9b88a18a00306345a54ebb8ece1f525a5cebb16322c443ab8533238221e48058b4b031e2a4c4ff8c731ff22b7a5a5c19f26e22d2a75dc19f16223fa48004b618742462a5a5d0011621275e7c98840939f03447ac458b8b161cec30a849720660f84456935f20d646d20cfc9cf1622067c4eb4659878a3c3a21ac4350cb12aae29f80811d752a9626292b681d7346c65f80eb1a912a865558aa516961a845504aab95562d82552c6a50d3e2a92803c74126f11b9e2b2856706c90aa614a82a90dcd29ae0568a6a92a325448135001834e3ff60c789fe9e4316e400f4af5810249ea4b5c7d30d961a8475a465f886605ac05c865e8eaf2c044e7818f0eae069c9b889fe8eaf1d5c0d38ff913fd1d5e4b58575034e1d5a51ec2551d611d5e56f8a9313fe2c4c58a8ffd0e7614cc1c88c730d42233420a8877091612b424d90830eae2bd45838a3d0c1e3c827fecfe9163125ae4b584cb22353f467f68c7281b347647c8877a80ab015406c4fcf8c3241e27dcc4c726313e9e264906e9f131a948164b418a4206124e7c1a1034e273a580cb01034e2d020d5c081035523469ad88d0929f02741ac474d9fee18243a64547a222151c889486586ae0d5404e856a88f7015428a856b08f6253a1e2c86507893dfe8b4827914553a1644182511455397606289b4890f0e7435b84869cb33adc6fd820b196d389639d8fee9ba714f40ab88ba8f7f1efc6e3c70f0e99272e0ae89ca9b6b0c547424cf9978229340814cd39aa60c4c69043af8522225c1d74c2b808e17cc8bd450f8a1e14443064c058eda0da25edc3b917b52ffe7228d1304ae3a3a5fece8b1a1e095c7204bfb849a098c72b4bf997f2397c1318d0697f309341258d3297ef0a1492b8bf51c96384c14d8e9897eb2fd471282891c092fd6143828f1cc52fce35582c497e302d43fa882897df4ae45f793171d2d2fbe8ab824b1bad12061db83b90902003a5f6cc0d0d6e195c2414beb8e0a17ec3844be98b0a1da439387a697b70edc5ed800e97cf2f9c8eb825d04c633925f3cd331bca097c74b4019913a0064004858523562e4c29d8a668d571adc00786aa973f1a148d34b99a2ca2e64698824d1cb92e66131824b1a092e565ca8c051732095c5f44b95973e2fbc1318b94973f)) (q (ReplayFast.packedGroup 6 0x1ce41b7874d12de0e1c50c8839107a287c26d853d0efe402c43b80872126285c50586e50ced065e2768375129d01de0828175071a27dc3d783ab067e065c27689ed0e7228a44f8836f0e9a01dc50c8a1f0a7a161411e89e7059e15141d88a17107220ec80587f9200a15340d1897912ba3a2474c8a130f26425c200423d8b0a1db44fb89ed00ee287c3bc87af07560e3447c88f511ee23cc123837f0d0a0dcc33e8ed91d121c6c39382db155a25e411e85bf0c523b5c17288cd10ee416c29a8a0b07d22512172d00505ca37020cbc4ed020a05d4511858106ea3ffc39089f0820b0634082836f02ea27c2082c18d14520c5c0cb81a302ea13b451289790ece0dc499a833b143e277c30b8105143205844f841058676277c3b39335143e4c6c3618a170d3a23e447a84db0a7a16143b88141024a049c8ca8157070a282c1e693490e4e04142049382870b125c3ac88a30b1d0dc6514833b02ea27b44ef84ed145227c49868a1f0c2e058450c81430a7a1d242c984db22ae05042c2861707364c8c19c86051096476c43f86c91ed6248c72b8ed70536387a18bc18d032e05d451281a312f20c5c19f89f109da27dc39d88f911ea28a43a68a190ece0e7c35f89c506461ca43938793167616fa191c5850a7a01fc9c1901d007e0494203431782ea27b427689f70e7628a44f8831705ba287c191874d14310c8e3e58322862f05d44fb8317067d0c8e47c88f50a7a16145a89105268a0d1c1a489e7176a42bc814867103250c5e514807f02ea27c44f6838509da1cec47c88f50e9a0ec450c8839107a41ac43b8317143e40cc505862b14262edc0818a6b142d0c5e2c2853d11f223d43e58b51220a4d141a489e7176a094a16ace87061e375a0cbc1a30a5a0634276877305aa41340ba8a2911ea23e44f8897913ee1cec3a6878314321444291851f0e863d048ed81251e7246540cb84e71f590b560c6832302ea28a44bc89ed062e0b5419d89de862f3f843ea84ed02ea27c451187210e92164c514932507364c8c1b88a190e5e0c5c0918c0f05fe36440ad866e86e3050c26d853d0a4a0424845847e864705d451484ed031a27c44bc8a2313da27dc2c0873b0e9a286419182dd05aa287c4ef807f26a2284c8258a1706e2422c50543718a6a40dc456906b0e3d0c8e39d83850e4223d447b88f307621fa441c883b0a0a14d44198ffb14160c8c87881d914260dc43af452d82ea4972237c4e5154105d60d3817486e70dfc3428f4e82eb28a49b8817485cb1d8c3d641758a5a28a42378ff902ce44b41b984ed0e721ebc09f81752022397446e915105ca15144878a870e9a23622a2c2cf1eb50b962768ac912a61d342838b4882eb13b40b3912d06e61ce409f82e5076220e441d900b0ff243d42a68545034622644c4898d11be236c1c380870e9a26dc4d8899902f614f42c289bd02ea046c944896488df14b42378a2891bb003c0628bdb091111be7fc8167034613b439c813f08de24344878a8713121d34808915111b32a8c283cf3f14b511be276816703461ce409f833f08de241c4848a5f130a1d34808807f22a2296c53e446f867e068c44c876d09da059c39c813f06fe498428382dd11b21d347a390d9015a2374808807f1cba45440078a5b16922a84352808726a2233c580885d16ca10ac2378b3707be14fc4a248dd815a0dfc3b681670f5e04fc2ca89b713321a1426d853d0b0a15ac23d8f4f0852149439391c90f7e1c0c2458f7713621a9487e808691b3059c09f898d12322b3c808807f1cba45449a88ac914b62b1c5b288d91585141e0d188990eda059c1bf9261067e44b43d7813f0a0e0dbc0b7898d1232404403f8e5d22a22b2452d86a515962d149a88fed11b314fc2134507827e4364056876d02ce0dfc93084ed0e720e1c1d8883920d6402c2838dc121ea1d8c46c901100fe39748a8800f1592296c3a68b4891b30dfc3bc88d911ba26dc34282831d22072426b87ad1d1d2266276889915162a1c557872113712266276912d02ce1ce409f833f21b202b457788bd113226ec569896112c6404403f91510e9a296c5ac4899827e13b42c0875d11324a84565898d122e2464808807f22a2296a577d06b2016141c86e8b531cba26ea066c16701992b560648fe694b7476c9b342e5859e0b944c449bd8146296a296c52d1451259e84481251f791d8653382828a5b069c7f481a3137a04fc86c8ff9017a259c3b043178af613b4296831694a317fc425c84b0c6d259645d815e8ec313b44b28aef027e404456a874d16b614f48ed904f14a10bae1758f2113111d7e41e887710763fec41c88330e424a849b0877d0ea21d843af853520ce170c2f990ea9e430b6c16a897e862f1c8c18b4a2990a227767fc8340881b103431a471f9e424492275c52d0e3e13aa4a7c2d5212a43723f4c9dd21391d362bd81231451139e273833e870f0b747a6838b212906be1c3853507c2136c38d8727213a22b483581af0fd2449409a80ad0d3a1d344a742ab85ba3d3435082aa99a3452c1b345ab8b56421a508c77726751efe30187be890f16948b340d181a2121a2f7c5c31421095612a85ee953f2a7c1338cd08787171c1e14899913213b261bc52d207d16ae1db85aa94db1dcc846420f804e083a4f5c44313d525a60298a6c92b317244b443d38a7a0f4a2acc4c112b1) (ReplayFast.packedGroup 6 0x11c3d68ef90dea3bac07e82fd104e201c4728de50a6a03c469948f584ce34ca0cbc1971d2d23ce0148c2a91cf155c9ba47f9808e1fe2471c89f039a169c8a645558aaa443246fc17f10a1236e03b8b0491b3155c89748c580ee290245ec0771635228e03b8a9491333f846ef488f885e47f243fc87f1dbe0ffc64d487f87f20fec64f4857856e1aea25dc4bb0c6920f62ee88109077165499f4187969a061a230cfe108c114d62fd8534907319543038a808ff3008c03147e9874a4b3a3e2c7c518b2038463347c581ce03bc65e47bf84461ec62ee8f9e8a8b17742a240039032000a3d6c4b705263e2a078c3f5108e1f8c4f580f11dc6103c77547718b3a47aa3b1cfad089d1d7e07090308ea7055c8e94751844618f238fc2bd139119c614786708cef46e425b85ef0b9a388c7788ee30c020864207917c8ce30d6476d466f843a388a333c4431dc6103c7be463b8dc60eba000c20d050e17242f98137111e22447c9880503be000479b458f99463b8c8a1858e8c571bc488f458f8052171c7e29179244d15f619985248af3239c4d7454d8de245d22a3c08f0be201247df45458c0218ea29bc247041d14d62ee863a8a5b1a44632911689db3bdc141844309d9149e22084431dd6104477145058c024292276cf7d1dc50e564fc839515f913ae5708a9503b228fa273c57913311266041916d0c66464223fc477227d11e65818b11077a2bda204c3a90d6a1f12203cf931f0d10068a18ef087972cb459984a31679065e10381ff040a3bc40cb8de4876315f4495438d8b5216d4349423da49e27ea054c0a900ee2aea054c0a900ee08f458f4381848e0e021b9c2051b7d06be054814f035e0dc67fc8850835f3f0405441a38a7a41a49b6935c81530dc403b89d101520e1c09f807715762c745ae8b1123b60dca054c86d00ee2aec1b8838d015201dc4e8813f133606bc5818931125a0dc429e858502ce431c0bf906326e23fe41c18a9515c21d0414e8b09019e049494490488153068c12381af00ee266c58180a906e22c7c1c0875d0cce34cc8b78d2d0fa2231437e88571a1634a447182d1094a2c2454a8f5315ed06be03b81af14020ec405d8b1c876321b40d7c371035e0ec2156c2ad0f710ec603b8abb071b2c445ae8b1c835f01dc4e883d3035e0dce03b8931125a04fc9bd41af8346091c03b89d10a7a06bc5da84db06e20dcc9b8927d07622a542178b1b05a625aa1b9c0771336028c123853d176a161c3e991190d062bdc5348b0909320dcc1c643b18d0601dc4cd80a314f2346a0d7c077035e0e1e1b48a00835f0dc403b8b1f0b022aec0d78b11024613ac58e41af80ee274458f8abb126224b41b88387035e24f21c3c1a30f9e0e1a1c6cd290dfa09aa1c3c0771336028c12383811a6506be1c181ae870b337c1888d2086eb01dc05180a913290dce3cb90570692064a0d4ca0513fa27e40d48a0286e301dc590436f8a7a1ec480e41a380ee068c1b4cb1d02ef05dc2934323964602ec4ce41a380ee068c500814f13b90c5e18b86a10d3e2a4218bcb0b0d4a2a5a172cf6719a10b6e24b85370e821a7c1f08546847b2c8487f8b1c834708f40d180770892280403b8b1d16421ce455d82db0e9a2c4216dcff902ce16543b68bdf0b0a14f426d80771eaa2a541bf813f16422b841c882db16361f4c35087a71db63be436587bf08f2149216dc077163a2b847aa8a950722059c2ca876d17be16141bf813f126224b41b9871b20c6436416d8af725122b440928fab019e02741b442db827e43642c290630a7a059c39c8931125a0fd429a8753115a402c3dc86a516120a9c167c0cf024a412214ec6a5092602bc81d423d80ee27420d1c1a300ee28049b889d08347069c0d141af831a2c720d3c0771ff228020d1c077163e2a5455d8ae1164216041c890db11963fec7f5872116390636390818c832f427c651418d8b0241020bac26d1d61041639483ca810f16545294077834e063451480870676065c514817509da27c408287390e9a286429e836f010e01dc47c88f50f5e454c91e81a3143e1f4c0d789e7176a0b9c74b8e991bae0d241918e4b0f3a28f20d7c0db0b0a07f447c88f506fe08dc9cb87a917d2397c5098f490bd6079c711829d12e235940638a16834701dc0438175020a27c41b78197247a28a403f89f722a613b439c874d1432161429e88f911ea1ebc0d189e7176a430c8068a1705b608f413586830f1e284c8458c33035e282a11ec53d03462ed4167823c85b7161447c88f52706407401f8406859f1e4c3ce8a78847b0ec441c900b1b821a74191871b0f261e748f89340834701fc3b6858506fe08dc1b98b9f0cfa1c9c0e486ab2186465410a82c6832f05d44f88087020a28a45118197067627da043c33f09da05d44ef8077020a1ce43d78a2913e20dbc3a68a190346021c2c2853d09b627c40a189df169608f450f87d305da185c16789e7176a070c6f98bd914a10b3e1bf8e96847b161429e89f113be23e447a916513ce2ed416f81c31bae37343c99383203a00fc0ab8406834713b43d78a230f9e16043ae90990e424a8429a88bd1186282c805887721f64c7c3a8869d143e183c0d1907512f1065e1b784ed0b021c847ff408782ea48f203bc07714520cec0ba89df13e205d4082838d13da065c51184ed145201dc0a188f911ea))) (q (q (ReplayFast.packedGroup 6 0x9cc807843b08a20a1429a406180ee397c1438bf903bd00166518e23008e06cc02586eb012607f474b8077016a3be42fa8293096e077c40982470fca037432790190d2a1144229876d1a662f9c77185450f4e02841d9800500c2458c08e8d9e81bb088c5f740b58c9217ec23b86c908fe0b043e28ad681273a5c65180771aca039c2328ef101263bac37181071339024e2328ef11d2e328c6b280e7008a07f403b804b016a3be436c82990b1e2c6c17d85e108a2209c41188070fe614dc72f8093031e02ca05ac3af08ca3bc474b8ca31aca039c02281fd00ee30bc02580b50f5a3db4230846308e234cc12382730046253c6f2829512b23b6c404832d06b21fbc3f2852f08a6037482880070986299c8a140b58c0e012c3248e9701ce01140fe8e5f0ed20a2c2f180b508c61b1438f86c8875f11947788e9719463594073804503fa01dc0258e230dd60a441d7863b0be61b6477581df1df2091c484911e88cb35940fe8e97194601dc02585d70cde3be414c846f04321da432785f91dd61b6c2328a97161608dc3b286948bf337940138e9701ce011403b8d3317ce023c7d2894f104e209423187e30fd621fc92080aa88df3a5c6b28ef90532012c2eb8ca301ce011403b8c33185e388c31c85f51dd6077c123846f0c9e406434a8587089a17e4293466f8d1219ba3b4cde51d2e039c03b8e5f17de0a2c90782f30b3a225a344c5fb009619242eb8e9719463594073804503fa30cc617829110020edc48c81bd0b3616fc4ad8fd7105e1da42c3868914ae3d6442b86c4923311bc74b48019d2e17ec02585d71946246431a459b80ee012c123827303be0bcc6998de50b36200441345378a6e012a2bed3850afa091c2818de48a6f193c6db86950a6e37924a7c08f17e23e9205ace9700ee397c04980b50fe6208c5fc82f283bf3e8c0ef4923848e328c6998be720a23dcc8a1491987ea0a44073820500ee012c207887f1dc61f7c3f087e500523e4c42288291ae60bcc2cd8247078210ec7eb40fd81fa0a4c31c49179d2e091c6068bf8921f3a5c69980ef00ee0a1415c884121f23e8a484c43b08a214d231cc6db0c7121fe1fa840f1f8a00a4771446f852201dc72f8bf908dd1ec643f87b08afb09cc9c24331866215f2483c579136d23e60d68a3891ef059c42842558c0e0acc12a444b889612842478af2878700a41e1471f8c0e06ec361871e842f085c08148f5951e2a3454a48f380ee483244cc07712f9222e0408850910b01dc59148578d86003c0de8856891b2cbc59c8b43091a2d3a3ebc03902190d662c983588f8b19240dc85e313911ec67728c9d07fa3b721e5cb2b07951c16110810c8a0717240138f96877301dc49643b7876e0ee428146778c9e06f481e87c08a4f193c2934671a1e62142333c473013917e61ac82ca8bdf2f24601825f1739149e3b68a5689db331c69384e51a61112e57b848d16110bd634590f68097012c47982150096222c17a88f28833173414c86d504ce03842fc8f9b05f10bd674b80770832181c49482b305ea22646ef85091aca1f143388987052a43149118eda88333a5c03b8ef71df21b5420c844b09da2a5c14b82991db625a46b244ed9a66091c03b8ef71d2e3be436a841914820a141588d6501c20be441288850f623bc410885ef194610ec29384ec889701dc77b8e9711ea112220ccef71d2e3be436a80770e021c1490f88f51aca0a6469980e105f2209c41287d7110a106465186770876199a20cc419089523ce6f28ef71d2e0984472c0770506112244bc827100e4802445c077271e09fc22447ad8c0e0acc7f146719252226408384c51071151601480231a4d112e10c854485eb181c12ac8991fc5012e02581fd1dee388c03b8e9704aa34cc13386711de2170c36f81971aca112c17a46719dee3a5c69981fd0ce2359411182f59dee3a5c699826700ee37941419273181a201477c88250daa0a4c17a467184ce01dc0fe82911f4a209c40392730f59095674b80771c463bdc02581fd1cbe4e3c14386451a6602448f5825523e620646f280ef1046328c17a822516d1112e1108077186630bc65180ef00460bf4615882707ea450c1ff87d71ef23df477588410b06112c33847ad84463792370c2930c73225c25b446f91163e8206ec08f01ba414405583f50876135220dc5fb08ee3daa1fbc1a514ed09ee03b8986830701dc54b40f180ee2672025ce23009603c47788e97040e3bdc36f88c481e3388c0258ef71d2e03c431e818319464bb42098eeb1dc61b8421e845b1495060e31e83f51dee3a5c47a80f1145601dc0c1883d1df21b543d64183808e3a5c77b8de504f6009c472880310123e4c3f284b700c63f1477c80fd1aca17ec23f8eea81e307fc1028de5194617744a592ef1b3e3bec31e841308363b8c27e846e80971b4474b8ef701e23bc438487010be6081c0c18d3304ce28ac13f804b0c7235920cbc2911f1617c20c1ce9701e23bc41038ef70b861c243688ca3032e060c06d933309963df4771914311e5060e36880f11de21c2474b82071946011c2458ef70b8630b461880771a6603bc0118267130225fc61582fd0aea14cc1fb88270b121f5c3f188792192060c0304535843e3b8a0cbcef71d2e3794130853481e33a5c77b8077032e03c46518ef71d2e23d484f8535850628aa078c8f50da2) (ReplayFast.packedGroup 6 0x15d403b800f09d21db43fd800d003a249448e8975092a478c4da890b10f202b47c447fb89d21db400781670f5e27742ca857500ee10545ef8507133e10a44c989970e72478c9858879130e41ac439901e89d31ebc4ee80770126249448e893b092a0f8482b89b526e21d741c180ad21c6242a23ec1670f5e27742ca807709d2429c72e898711aa264c4ce87fd0d42235c20a88dd0eda26443b08bdf218a135423e87d31e4513a63d789dd027e15d403b800f077e13a43b687fb001a0074492891d126625d48f189b5066a4e7443c47fb884e13a44ee8077077e1ebc3b6853d09b6003c09f85950fa6141c06b8993133a134c4cf92f925c513a603b83bf0f5e277409f85750126249448e89331276478c4f28878884f1ebc20ac9dd084e397420a442780ee267c7fc8866882b277442b853f07ea053c2ba807720ae3fe49b8908901020e0c43f833f023614a40fe88c7084e1f4c18b86cb196a01943f0884511c21d0420a87b91196189427487fb0ba200a47a292ad0781238603b8ae316ba2aca463cff907920cfa42bc9dd0aea01dc4da90571ff24dc4056838310fe238442b88c7156a0f9456d4909808a1a8420a48e195c62c3457d93391531237603b89dd0aea40bc43c906b2016440c6398997214e09ea46bc1a50127277403b809311ae250446cc5071345235e4ee93710126277403b83b70a0e267c4d085332132262a283c167027e40447fc91510a0d024e4ee937100ee024c281cb2908cf2c647fc8ae707ca2b02049c9dd00ee024c03b887f08ce140c7fc8abf07ca2b92233c9dd00ee119c46586251ff6235a43fcff910fd235e3ae80770a52426c46b40939cba268403b89dd1cba267c4cc89dd00ee024c82b816f07063fca233d0571ff20e0c23348d7945a2af2459ce5d1345225e25091e090ff01dc549807715be1d5c8038b0690cf219c4cc477781024d422d5d089024a02042668c6f027e476c29e9011127a16ac4b3805b128a0cb43bb486780ee262c1f2899090c3129c24d892521e22bfa42bc077156e0f9456e40458966011241fc49d1615016e00f8fbd00b520be81784ad0c32219a412c63d0a7e477240bc1711aad1fce0b88d468eef16545e0902d25cd1d8626d89d48e3f030c1ce82c88a8f14cc84c448d9efa1d821dbc8dd11ad08661d0821885e70bcc6394219a732086495143358da20cd21c5c6b50e3d065e10381968003092400040e181c2151a155c38b055504ce09987f2828b0edc0a2441b876e22ca1e5c3cb09190fde06d83f685730ae420d44358eee10d2400c955107d0f562d283d4884f0cec21347f387a627623f5c20918551fa63bb886088f7146c23d47c58412288230ec2070c391eb63bb8a728ed312844c94765898a4b023a1c4cb11b11a5603b89308d1301dc570466f899a19849a9466b80ee2822049d05707060694049899e82eb29e46fb81751a35094e1298acd14fd198626693868c7701dc500463980ee274a2fccd8f1d3a139475745378a5248fa1d2c1bf037a29b2109c3a50a6e003a02fd13b0c36017c45a8817042517d625686151fdd167e574849515d5166e25784a915e1163e845840c8afb05dc5004545849a39da29bc6c30fd114be68d852f1d6114d66348c628a5f110c74f450380ee2c9a273c077140d0e961d286ba88df35bc0708eb688cf437486d8ae2835306a4504446580ee27fa230c07712ed103603b89f8876301dc4c943af948602ec4ed43598d46162a074c3df08cd037e07480df155103a607c80e901e6314a19bc5a723390cd618b8b0e85e73fd4495429799960c3c68e4255861e3afa10ccc0d231506ce35f839f12da278457687432212284488485bf03964cc208ecfe9068103f639d90b081eb19841d840b5860e0daa050c8e1191a03d462b409389ce2682025c6450cd501162538994800b328c74b80f9000a3a5c6518077008a012c71189291df2024c77882110db22902049c00500960284711404b808a001474b8ca300ee08145208a3f00963bc437186d91dd63be423b890f0d96063c9d189da809701dc0028ca31d2e0814022804b01263bac07e8cc91df1024e025807712fa28fc74b80b51df2063c14989db018628ba022c0051d2e328c03b804b1aca0114049811d1de2084452086d91df2192412a86071cbe1da414585e3145e1c7c6998bf90d8a118c4a7411d81260014050cfdb0095024e6518d65008a001474b80771c46081414880931de217c42f9881303be1f94491409399463a5c7118205000a012c664846e800b3a5c65180f9012607f474b8ca300ee012c0028eeb023a3bc437180a10afa02840028eeb1d2e047477886e303fa328c03b82151bca2fbc28140a1809604740028eeb1d2e01dc651809303fa388c11480fd1df2245c22480a104e6397a08ec21d00960014775809303fa3a5c65180771c46011c07e8ef9122e11240508e5f0572166c562828f1db60e8406ec10d10d902860238077050e0bcc0ef88230b3e20648f58d32800b024c74b80770096001453a8ef901423bc436c8b1b133a063c0d08a0313a6030c062813f062e40d459240a18126012c0028a751df23a5c6198c2f0bae180405082b11fa6037414b8edb066e0cd420640dd80ee2a547fc92448143001410c806180ee2b5a002c09303fa3a5c651804b1c46011c0028ef1045217cc03080971b6e)) (q (ReplayFast.packedGroup 6 0x1d240a1800f10e20e9c0a6c077047e23b2007c39b001d041603b8b02801f1d242c9800f2652050c95a83cd24f2022c98687670ff6161426d8da70efe3eb447d90cc801f14f43fd84db02820fbc26d853d0282022c1f9801102863f8493c85850ece003c082814d26ba1d9c98d858509b61dfc47d936307a21eac1a8928c801f1d2429e859309b6050404583f31172050c7fb930d0b0a2d8c991839b0d923dac86688950676003c3248351060e3a12155c0770457063c1b440178b0a4c3a007c33b0ff60dfc4c1837f0efe1db40458585037a003c0f78f4910d5003e11b822b06fe161419d83070116050c29e83b5001e49e427c859102ae4a7c39b916b002e07dc486884b0912220c05688fd11fe0aac480432b865e0cac1b0435b80b20cc20f7c1bd229506a61b383251809026e91a8a04811714f426d81430dca1d2c2d985b10b4a1fec2c2809b06760c1c0f790c10bfe1824292860507e2022c27d935d024a055c7c0801f110610cc1ad81a9021a11443b687a286b716cc2d8858509b61e1c99e41a987c6134c46286d71d6a3cb43718f228117050c26d853d0e9607bc29286050c1217fc2c2833b060e026c3c9879d0e02022c6eb8eb51c263ab475882030da62312045c14309b614f43a581ef0a4a181404d8793205217fc3ce870107e21824860858506760c1c3fd808b118a3cc479486d51e59022e19d853d09b6050c37285b30b62220c0ab808b035216ec192893c83531c0403b8485031e06a20f7c58506760c1c04d85eb06361de428d87930f3a07bc27b85fb1896304c5ec8be5189a173c36a864304c20a4c0ff866906b6077227bca3709ed07be30386010e02304c0f78bd88a37161419d830709f6055c35484f78b2a295491b817713b509e603b8a2e8137050c29e84db0136182419683272471026e19d8279178614f42c2809b09ee146c3b18b75146e055c20984f88ec709e45e1833b24aa026a28dcbc324aa16145ba8a371ba61a0c31e44f797964164224409b867609e45e1809b04d613da27acdf31d5a07fc718409b8ff609e419d84db0a7a050c86085ff0e9614941f884f50f121e3c5e185850a36026c6e991128a372f0c2d985b10a7a161426d851b0ec613e228dc15711062f9c51544f5978616942c284db09f64d740ab8f81110628ac13586831efe2f9c29386bf0fa5109e03f886c84f309e41418585084d09e62c28279084f0cec18341ef989a146c3a5910b0c1a31140f7820d146109e634786850ff6161413c84270f12026c27a8237148913d62c287fb0d1e09e4213878901361e3c34282470a7a136c0a186e5029e138c27a84d1099e036c04083f517b22ecc6098b87041601944f187e11876201486589591889109e3478685028614f42c284db09f64d7421390c10ab648b43d344f58a7a136c0a186e50ff616143c787890136146c6098c4d187a30cc5d986db079603dc27a8173177d13d629e84f5210203c204dc53d09b6050c372809d0e9616cc2d890c10a4a15ac82483f10136413a400c01d035d1fee2c2814320c51aa63548b728ec3092c66184e519f91d1613182571afe139472046a1864e0dca2dcc26f1d61168627482c88ae341a49a7453584b6392a294d069162d06361bd818c8a07160c9ae450185b2404a274c0c70a0112065a0800f09861202260c585211d123600e89ac860f14f47c891bd257a4d7214ec3910539039e993853501ce03bc65f42e59ece3eb400f8365060e0b92242c36d035d017e16b805e89070c2c743447d9af2364c1068dae88cf120c24283ed1fc501e603c8103021a130c9314427807e12321b9c467084e453c1b9446d996e32ac2728c6c88cf109c63b81ff18f9109e64a914f1bad10562d48308876f1c5479c401383ea07cc2d78012866b0dec0544317949a1682167c4d92509092605c82391d2905ee1338e8c826714a484d409382ae043200ec01d13ba01dc04981a5027e40d44594093834a003c4ee8093003a04fc03b9035127e2362049c9dd1fd2007403b8502810f069400e8077165224fc4a089dd1346141c233401d834a021c0bd89dd003a04fc2ba8077012611b41e68249026610ec18b88d5133e14cc1678997256a13048b98745067d0b3e80391c3091e1a949cf8990826704cc18b8994826704cc3bb88d4849316141e7846d0a7e0b3c21384150b5604944c3899f203a3d4c39c871b132e123c99b40938f5e01dc049893b1226151c49b4087834a05ec26d89dd003a059c3d7813f0b2a15d403b847d050a0cd43b6858517be092421d87d3062e26744cf80450d4214cc39c8909070606140438f2308e6134218bc585079e136c04090c31001092603b87af076e1f4c12489951242141a124c1670b2a1db45ef87af00ee3f9c80d8761086210cc98291630d960c5c22482451bf239e41248eb4866b11f4142817b003a1ebc4ee8077012624ec3e885b30b72235449986c71cba218419a8f23124a13242b8892088fb05ec4ee801d0a7e1ebc2ba8077059e235c2c283cf08da105421d8427024a2d2c844901d1322267c4ce871b0e82011499b4427859e059c09f885b019a261a20ac46d059e141c4c3899515aa407a167d371121505ee0d28426803b06943d789dd027e01dc23e801d214e39741db88d511ae105486c807713ba39740b388d502f6161429e813f20c60b3a00ec9dd027e) (ReplayFast.packedGroup 6 0x17e2172c87f02fd059605a87d282c7059442c40b5899604242658705016a1a1c2f184cb12ce043205ac163016a160c265934f11fe43a47bc41cb80ee007458f4163816a160c49e8f790792072a05ac0b502c6072e7c8893c82c702d40e5800b05ca058c27080c50186132c0dc859511fe07441da85a50bba1c0c384894910c10b962f181d10d0d072e26581b9017a02dc3eb801e816b25fc05a84cb04461c0a05ac4cb12fe02dc0dc84570abe15c40e480b517d618143568603107624f44bf84570aca0f243e78f7909de1eac1b68800816b25fc26584570ace15c40e581c90aca02d4384909f26a102d60dc84cb0ca616fc06180c50d9e02dc05e801f0f7a0b9413880b492931ef436744578996252449984568ca702dc05e86530ca211624bfc68709961f5c48b497d8f921bbc46a44598b2a45dc0dc801f008211624bcc5c707fa1faa4bbcd25199e0c4c6ac49759b263a1c1898eb692e7063c24b4971892e063c082496f831e27ea3fecb1f003a2f72224c583098a10bc9ac87fc84c301dc45e808724c9091e12382608433091c10c4367848e112200bc01706cd25b64b9836687df0fbc1b341ef83de0d9a2b8c2470ae1092612483668a53091c294496b94ca0d9a172c2e506cd25264a48366859f0b3c1b34969a6620d9a0d9c1b306cd149e123852692cf091c8fd438d848e0e3224cc2470931115612384548347091c0d14965848e2f0a315c2470c5510d621a836692c72bb41b34961a68a0d9a46cc8d906cd0bd617a836692bb091c807495b848e29ea06cc0d906cd25561238bec92a7091c5e64951848e295a4a7d04706cd25167e68366918b23141b34941848e3dc20e7c247039d24fe1239384927b47641b3493b848e3e5249cc24726d124de1238fc29267091c8344931a60a0d9a3d4c7a906cd24be7aa8366924b44741b34923a5660d9a32bc2470cad1dee3bd83669243091c497491f848e458248ecf5706cd246697e8366922f091c9624913848e4baa434c86906cd243e123924c921b091c901490b9b360d9a484c2471819241e12391cc9203091c8b146cd848e1b3247fc2471ee5201640283668cf719ec1b346798cf20d9a47ec2471e7909de13b8366839307241b341d5848e07521bfc37f06cd09d613a836684e709cc1b3427184e20d9a11cc23906cd227e123889e83a3091c0e841cd848e073233ac67506cd1a1e34383668d2f091c34b4699848e1a62122c247048909f613e83668d1b1a341b3468b8d160d9a0e5c1cb06cd1a0634083668d27091c3494237846e0d9a11dc23b06cd1d6e3ad83668d1f1a3c1b3444782964302214c4290aca41fc22348fb8ad63e3421c48f180ee280c474c01d1179238e14792128e8b1d14131824b18a91d866318d4119e6087c6a8474598ae095c63f44c189821d8413182651a7a354c2728ccc89db2e643a28d8b09da09346c084e51ca91d862fc826f14dd1d163a2876114dd000e7c980028983362c27682671b3a3b842728ef484c3238c224425f84be09821f7c3ef098107be1f781ee85cb0fbc17240cb87de032a02dc3ef00b50b3e1f782ce8a0f0fbc283466f87de19ba0d9c3ef036519de1f7867690770fbc41d418787de061a470c3ef14b523761f78b6687ab0fbc1ea404f87de013a064c3ef019123661f7910880d70fbc03542f587de0bd2067c3ef019d235e1f792e08f1b0fbc3c640cd87de033246ac3ef12a11aee1f786ba918f0fbc66c48c587de4ac245cc3ef20a922ce1f78b5091570fbc839489587de455243fc3ef16990b361f782cc90e70fbc8ae487187de41ea435c3ef115504ee1f7813a90d30fbc974414787de051a433c3ef1f5921861f790a290b70fbc7b1463187de18c235cc3ef0d71215e1f79044909f0fbc81e484b87de3d9a402c3ef1e9116fe1f785be803f0fbc00f47fd87de132c2c184db10d115e62bc8b468ff7430c27447d19d523a3c1378d1285071e5c3e8426b850609aa24bc07713f50efe1df8af71612125c58d422f81223f2411747c581ee2e02258c7fd0962266a29bc0770eae063c29b8a07213619aa3b1c07724151cde1628bf704f11c063ea8f508dcb301c8558bb8880b15ac20285930d891b5e6ac8d4109ca333a364c111182209345d846a98b0646b427f439580ee2bda1c4c38907291a568c18347219d1a163428b770b6613945bf4685849e096c537466998c6099c64a45ff87fa1f122e7ce811a420934728438581e60ff414787c484db2f147af8b8a84bf097c1368eaf06223a02130c5cf070a0c441308d088b9f354c1308d188af300740c78a1480cf019c2bc85cf092612745a145cf920e019e03385cf0936127c4d645cf80ce26ac2598b3c8af32d3c2bc84a9167d147e288851f0846114421245bb9bfa099c67345b3a52633f22d8c24f04b634421d3c68506cd05361dc801d029906fe3a481bb037e0e9c0a583388a37247c474429d8e820a7227bc5a5237512261f781bd226111be03b8abb003a2d7a224d1cd04b110ce1bb81ae8547392c75a82a31d3110c62378d5884ff09fc87c43ef80ee24e434a801d02ee23c21f1c44316010f4629891be84ff2fe44278d1a84d709ac1b3425984b209fc1b342819b9637541898d7084a30a041288366876b10c47c6845686d313a4081436780ee11221b0c57325550cbe3e88dc8847f22f43328104801f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9dc033813304aa336c0b68d7484ab019c237828504ea0a5c348830f1c9a166440e880704aa1be4761469180ce0a1413a836d1b06166440e880712161be46d544b19cfa0c3c6c6425588de0db44ac8255121512b646287750e310b2e0ab8850858300b407982f7104e201c79b8959095904ce099837f096212ac033827708de4b4c165885102ae03720f6c46f050645c2099c59d095621b40f6837f25b207b42eb837f25ae2bd416084ab04ea09dc0a6840f02661a443fd82c7043a3ec2348c127008504ce88885d7029a0b34237869f09ce18ec23281330cd507b6160837f096212ac13b846f03da16743ea92d30d220bd40ad8157255208a435890a90206296426180ad05761f1c230869f0c761194335923b0c951a460a6846f25a60bd40ab8127024a19061b4886c8b3b12ac42841ed858209d40f6851b858e3f5416441ed86fe12c413b846f03da1f5496982f483db12ac428870105820dfc255827703da21b4237815702a64b240a680b9017e238495d92a914b227841418dfb0d3e03920f6c37f02ae054c16084610e024b5c25582770b3a146c0f680b910d91676013802d18ae317436c8c6083db0534237888310da07e40f688e10e5e1f5434f80e51cb1146e0ab814f07ea0a1413a852d0a363cdc0e385c10b3a17242e981a50a9a08c440e87e300ca32a49128cae8a9b39949128e708a3714b41bf82c108c2053c1fa84b1050a09d4401880910321f9428d86910c8208c42a681a500c9153663f8c830db2321a28dc53f029e0fd423785e10bbe448c06d8a5900ca27841418c99062232da160c37f25ae12c413a864923ca31942f0851b14ea0b0438084770a9a040436286b723120cfc3b4c7490671146e1bf91e50bbe12c4255851b0ea61b0c26784d1067e0d0404281028ea709dc141871f88de0bd4436891b10a1146e1bf91e50bbe192496b84b1095609d413b846f072e0b0c96581ed0e3e0a0c36282f510da040c261875285eb146c17a471f86661e0a17acddd05ea3b4a380d2f509a91bae2fd860105891b1e7868de7062a368a35bc2c50dd64792258c37f25ae0d4c1a384ab04ea12c419382c3058a192482686c5018e21b2258c37f259212ac79c8309022e2144944833f215221b2165c2cb1bda37641898d7485970b2c760830f1b5112b62e98f1c895742d40619371122112766f78f25062a36aa17ac3151b310b2e18883151b2906660cc8687059626a424d89a6859712b424a89b2833326ac24a89a480cf01dc165819900ce472c254876880cf066403382cb05ea1a0433a849d029a1234242449d85ea12a424789971ea621b20ccc06705960bd43438b03132a166c24e8aff1ea606644fd42f5893e0bd4258449f893e266c25588bc893f12a4253899c85eb0bd424f82e3008b0114582449f893e20fc4ce42f5917a2c0c171849e8597019c0a6836d05960bd446e807716061a3433d848d01510bd603b82f489671c7c31d42f589160bd4960844a85eb0b2c033848b05ea22f424892c316110bd616580670916196c1d386750d022c7c17a8707029a12343e742f588de0db43078b1d0e4222fa165c06705ea12cc1658460896709d4033871f091612cc24792c10c9701dc42c44b38d0e25ca246c84f13c11186130839f0e010b2e033848b0da20b2c3fb83bf08c2030c36883bf0916222c0864461820e24743f542cb85ea1b44033848b07964b5c06381070596247410d924a85eb019c0a6868f0f2e0bd442b84a7076300744b9406792921b1c32586b700ce122c13084b3095a4b041d8848d031e1182246c9cf09192526363806706da02a446ec68f02091b1e03384850c961adc03384a704c1192e033864b0d8e215c1b680a906da2374247880112e5237603b836d100221660c789fc90af0e9c13046c7890a0f2e36880770795192e033868704c2192c03b849e8c971a1c03386490d8a18142fd848b077e192c086853f01060d12325c6c70849019e35a911100cd14b603b8a3e893f14b4584849f133514b6259849b132d0f2e9a1849b15fd019e35a86c30c92122c325868d0a5a0f2c03386c781061a2e04083448c971ad43618649029a213c46e86bb05821a2c32583bf00ee205c36388bd033206547d3899c8d8f122c42b87d7093e04243634857891612cc24d8997020e02044e64817940227f424d8a028fd70204041833c877f01dc1df468b89161a3c08480668a5b1a34345852d07951f76086897a8faf01dc5844705a17e2142363c077133503ee2e180fb07fe1b743f546ad93e60f94502469f80ee1a6e05d92348cbf22140bb88f08ca70a6c9094195917a065431c46519ca6180e1888e7a8bf31ad416445cf8df20a0a2b3c32d058d1486092801e88cf38ec6df83111c350b2e1638349059511160a68275088a23121f6c93308bd0b6e2e185f30412187a0b1c7e912a1021e05a85cf010e12fc062842f1eca461429083ed143a119c36381630ca240ac22c41878d36215a043c0b50b9e1b2c061808700ee2c242b38b210eba121413081b902ce0e7432f9371207206143d6818713a21a2428986c5008200e416d85fb22722bda2e7c165016a098403b80871642173c24288171df1173e34e869f0fba2c222b3c1cb00ee059400e8abb086624c22b2c22112cd13be5d882631821115e5bb8eaf04b634621e4ce3d0b9e096c68443b58d0a) (ReplayFast.packedGroup 6 0x4562378a8515720b7442a8aa70e4a2ac2066c72f1d6e02e603b8ab880cf1cbc23781fd068a0cfc0338dd71d6e0c541888d931d0e055c35040678e5e019c54282ed1571019e0fe8dfb1cb208349768f2e807f1a3c2298451087600c413b84e3007e14346098bd903c6405c10581ff03fa240c5c38a4f17c900fe26d845308a200c413b803f03fa0d1429e84f91f96055c1b9403f89b6138c22984510cf61a3434780b9068a4d745388043007e019a05cc4db09c6113422984510cf61a34347814d007e019c2b5813b069a0d4c5388503202e0d04288851303d20ce2033c68f08a21a3421d803104ea09dc1a8834b02ce019c05c83c51d3e39a478b8eff051a03261d6924681730cbc6eb8ce51bf2379c04880f3075a04ba033d2bf14ba1cb438f403f829a213c88387730696010a018c03f0d6e00c40338453007e053408a81530172418c09280cd0c8102e608b80b904ee03240f38229067d032605c80c900621a1c3478461022e06cc141827704ea0a1410781ed022a4dc4033844d08a619ec346814d11b2212c09d8351026507b662686d9188904ce397843b08de1c64436869f0a3e14dc2594117807e04540a980c900621a3c13a814d064a1cbc4a1852b11b104561a080b904ee4c841a240c9822a0d1413b80b9022a04cc44180310d1e1a3433d81170191078e5ec83c51875045e0a68116826700fc0ad8067006219ec3468687029a0af430388d9026644444e4413389be164423a8331067d045605c8067007e00c433d868d0d1e1a1c13b814d264208a415e8607057e236426f834102b6054c3ea8185071627242c884750a4a1c54387875281930db440088f2817300c4343868f0d1a19ec01f91110172019c13a81e3019204cc1928347067e087416240c9829a240c39789051fb2132410e82c7058a0454064886c822b04541a0413380621a1c346867b00ce444405c81e304ea04cc1a08345043a0e5c162413388de09dc018868722221a3433d803f0172079403381e302a604cc19d89430c6d079660f8bd9062231420f1c5fb09761b12099c33f043a11bc018868722221a3c03384510a0609d41629371069a0d2c43680430d3e039462740b9829a0b32033c0310cf61a34347868700ce0a1413a8277029a02e4099803f00621a3434786870876019c13b814d22220b340f68def0e5a1cbc3958fdd09c607f432c4133806219ec346868f0d0e10ec033828504ea09dc0a68351068e0d4c09991110dd61aec46c826109be30f46f78d491cda3a9c227802d01221664787881d103e201c3f781c705de02aa099c285029a02e605c8117909e1e0a05cc2831bde35247368ea71e3e25647e48598807f00c43439111007d010e2298a0c807f00c433d868d0d1e1a1c13b803f08a6113405c8133008616bc26f871706a21012021c031007e114c228868f0d1a09dc13a86870cf602e40998f85089a053446c83470c0e17ec36082c30086045c19490f2822f1a54184404380860c241a0835106a6045c25a81e2808713fc194804303c60d14358932083c7057c080886c808705340f1815d0a7e010c269816909d1078e1a28541082e4c82099c45308a2053423782f50e5a16bc387872f09f2144c29e83450682084c0f186c5067212fc08ac3a3032102e6018803f089a114c228868d0d1e1a1c13a827708de02e417a92f31e761cb4388856b0e5e3f9c27c8b350a7a0d141a081e30ace4c84162817d0d6102e6018803f089a114c13a80b90b5e137c38b8325068e0b1416481f90682086c5bc8fb6817300c413a814d11b20c941a381e7058900fe018868d0d1e019c13b846f1bde36ac18a830f1e4a3e147614031806204cc340814d007e1aac38986f10dde1bb43688067050a09dc78f8def1a923a9c10682c0807f00c409984ab050a09d415d85af064a0d1c4918963043600fc11780dc807f09d40188325057616bc16a834712c604cc49181e5043612ac164814d022a0a1414b86fd096221b405c85a1007e1a4214bc27500620c9415d85af068e258c491821b052d0c96193832505890b560188347067e00c415d87150e261c5c09983a709560a1413a827708de0b143e4821d04361f3c363820f10da1a7c1d684e70c7619ac2a38a04857700c4099868104ea0534462834717e611140f3c1e7067d095616a8d92846302648cf4031895621b4099851b0576095437e86fb0de21b44142827504ee11bc06d84cd0462008453380308463083c380877505ee209c4118807103208c41878f370b9236ba118c2311b911dd623e830f1be6084463b47019a4a394c64c8ed11d9608445c0451b8266095437884ab04ea1674436810100fe146a2b3c56705910aee0998255050a0aec11786b782ae1672117c6fd0df609d413b820f9d5a375c68d8e4b192a08bc10746b18202064215dc4ab10da095425881330de21a0437e86fb0da212ac142827504ee036c2668f8110a2246c05c80bf02021a4415d888305ee209c41188071032071c73485991a810aee48d80bf017205341d382bb067e11140a1852b11c21cba348c85101b60e9c368814d08de07f417b8153104e238434f88070e5e03940e38f18896304cc255828510da1bf437886d104ea09dc06d8dc904622064411807705f108c62cc82310c8e338212ac25509560b2c14bc4ab01b90956033827708de09542588dce84ab)) (q (ReplayFast.packedGroup 6 0x1a04538834104ea0b520acc0570277083c19f4117838e47e46874057806a01ec79d80110c1e00c413a827703fa07fc0fe83a705923f2c18b855b0aba0cb41b5401180f600d41d3803104ea04ec008805703fa045c79d82c305923f2a08bc1fd08de045c1888c19182e0a0208bc1fd187e3aac620820b1f9632bc0ac834480af04ec008803508de015c08b8311058a3c7437e8f2e858b04ec008805708de045c1888d4f1d5609d473880350da203dc5c08f2b0dde3cba08bc0570276004401a82751d92347c73f8e4f0ba600b40488f37100620640908ec70dde3b2a073c3a7022d015e79d813b002201ec01a83a7006209d40a680e705860b1402c805703d623143878525059313c439742c7829a0cb4538897c858b00c409d8035074e0b24163832d05890b2601a8681074e29c2163c275210600c409d801100f6039c01a83a7058a0cec42842c5920607ea161c5950b26156c2ae922306d5039e01a83a70062039c48181f681cf00d434083a70e5a013402980350d0e3d84368803104ea196c2d781f5065a0b0c37886fd253a3cb46a88e7301ce2e02161c0350d0e00c413a81070586356c06f87dc858710847508d131d3637ac6474011806a053430088c509be1be403d803104ee11bc00881e5043a0a067e5815b0689004601a83a70c021bec03d8687006205347b0821d0e5e335c1a28a4f03ee13cc1e790c3002221ca09dc07b006a00c413a82770502122c09d86ed0df20b0c16282c7006a0e9c4a68f3b00f61a04018827514e21cbc27984f105920b341a082d590a2059c1cc836a859b054c96f886d0b2a43640b38fd0859300d41d3894d19ae0cfc1a2814321160ce41cc886c858f11bc23381e70366055c1138293146628bc0d689c685870b0c162c0350df201ec13b81fd26ae0dca161c0350df21bb403d868704ea09dc2378e4b1c263ad40f680031ec2200c0e38e9e82770a0403d80350d0e09d4237813b1cfe344c7228311005a02447558f611d3610fc16181c7126a20241fa80770fde04142cd80aa858709dc15e413b850201ec01a86870da209dc237813b1c2a33b41888e2f1ec2389c16182bd83fa07fe9ab888282770a0403d80350d021a1c368827508de07fc15e80f705860b1414382f7104e208c403881902750b1672783110a990b0e07b802d0baa0afe03b8f96857b07fc03d80350d0e09d42378d1f19fe0c446a78f611a76456440180031a9a1bbc6a84281806a0af41408d430dfa354215ec0350df61be47538e2d006a1be437686fb00f61a1c13a827708de07fc8b88f231cda3d840018f0f10064562140c0350cb60a0494e8ea0850300d41408e2b0dfa38c2140c03504ea07fc36882811e3e39cc378809101e647d479642818da21bf43778e6b240e3c6a0b4c2eb147d033e58089990952124c5a4407b82d20a0479d8035074e240c8d6872f0e1e433c2ca8ff906820cfc09f853d228a057c292813f029a3fe486c833f251201ec06783f282d30a0479d8035074e00c413b81690df6240c8d6872f05821c3c428853d10da13144e59071067645148c6416990a20a0479d8035057a05a415f886c858311bc2c987cf25e50afe0a18687074e05340868109211601a403a88ab120646b439783f30e1e14f445d854f0a490af619f82bba5be21b2140c0350d0219d41d3827504ee053414088d7109e29b43b9932310a221b43ff911a83330664250848f134d0a0623787cf05e9037614080dd1b120c446c840dd861e36d201ac0dd006a0a5e13a836d14da200206ed11101b90a0e6e48d87062a39ea06ec035019a1c5c38a834706da1f0c40040cd868e460c7fc8308806b214488880cd006209dc01a80dd084e23ca06ec15d02aa11bc0fe828305ea095406e8f3b10da020415d428383fa0a0c4368081052d0aee15d8ce502da35e215dc1fd041a07fc5f28a611c610a5e43681fd0d3e18f431f84f485070c9c526422f864e004a06ec46f05ea4bcc3ce8f3b1f9614f4397403581ba00d20fccdd710de364a01ac0cd02be14fc29e911108de21b4086869f006a18ec24b840d08ca04f609190e081bb146428e8143027a07e41a8830906fe0d4c06e92c883f34444066827708de08bc17a40cd819a0dc4066833b03f2083e7fc88f283f30334888815b02ae0cec0a9803104ee0dcc193832d03f221b42ca9001218d07e613b911106e600c4237810d0206083c7cc81e503da18042fb8608819b444401882750cb603343ce8fab050629b40fc42838682055c066822f90da0434107c79d006a4b4a100c10321b221b2066c34102b6055c0a980310cb60dfc0668347076e441c0fc40dd80860372066c277026600c413a846f03ca07b41008a6d0e3e21b40868077248e0334109820f050e180c6e4421380a63d2a107ce3b062236fa066ce5305120a1c14680cd1c3504ce23781331839080632d81f984c20db403b8485100215d40c7924709ce19ac17989f283db375c75b83111d0d079e0d981e70622394c6928c990402386a0f3ce7b1ab238ec1008cb683673b441888f3482771dc48fc413397ae0c44627412f89462bda08bc70f2359045644781fa819b29d478583471da1019e03b803f8eae2c4201ac4510d1e10ec018827504ee00fc3978067019a045478c8e7b1bf635640e38091006a24d4401880907ea20643f7812101563cd406d90a10861) (ReplayFast.packedGroup 6 0x9d413b808901920cec79c85af0006055c0a981fb00a60802064c46f03f20a0c3638289015301dc923408990a201ee01b80599ff2415c1a04057806e015c02c9057067901667fc8057800e09dc0188001045e00d41d3814d0cea1a0401b801311e6220c02b891510da1a1c1b680a9031e125c250868b0819004e427801280af001c13b8031000208bc13a8035006e1bc437e805711061c140ab846f1e0a01ec06481f880af01ec13c402d8a7a4d747c0901c80274cb446a400780020d1c01a814d005a23140008031060a0d04003821d0025001e13a80350dda1be401883a70002001c0a6802d118a01ec37d86d100ae0164182835108de1cdc31990c7071201dc242853115362a7484c8a9880f72fd415140599d323c047858d370f8a398a02bc1fd060a0cfa01bc347000100b60008277006200d41d386f90b5e18a4340872d068e189c30086fb0d0e09d41a2802d02ae024c06683730b6d00b6237849d03f21b1c5fa83ad11e9001e01a86f90dda1a0433a814d00590006003803104ea00041618056800300dc003800100f600d4368827504ee053426f811106022dc45c588c501de181c3008bd50bee2e0202bc00700f600d41d38031029a022414080590f9e4094462805703d20d0202cc007006201ec140821b03fa09dc01a86750d0e1a0400080370112039c368827500b1039e0a6846f0dda1bbc378860711ae1b3c67291711bf637cc07b85c5058a118c6f986d118ee008c1ff80e71bd24aa48db8f8081cf10fc1b14089800e000403d811b006a1a1c1d3803104ee196c237836d0e363d84164831902b23f2c416821d1186022437786f1084233946f98c771bd21df46f783ff087e2cc2044c1fd006a0e9c34080e7006e001c000807b0da200c413a8277022e01666e48ce518ee37e404880ef23e900de0008035074e09dc6eb87cf006e09dc01a807b00022f1c5e28007029a40944628057068207a41a2405782a6056c304403784ee00d403d80011bae001c34083a70062039c08b4007800e000403d80350da209d413b80371ba236ec66e8dc5050e03cc2cc881910460af417b4037806a000403d86d1006209d413b86fb0dda1be46df8ce51b92375c6f78df901e60a1c3e2827b03fa024c1a2402d909e1f02008c14b07320ce2003c0070636183c000807b006a0e9c368827504ee00b40ab8883041e0042016c371000d00466df8ce51b92375c2f9828701e6101c0ee40078c1e01ec13b8003867e0d040ab8228800309dc008860f0002001c114833f04ee00443078001000e08a41a28057006a0534001852b1189000e13b80110c1e00040038229006a0e9c441807b02b600c4016800302d2015c13a846f0e9600dc30281ff036100de30686ef0de21abc94d9171084a03cc0cc4007805a015c008807b006a0e9c018827504ee11bc01b815302b6001c02c81f3246207dc199832d0c164e246d387cf03da19440d9820d051a4a9202cc00700f600dc0ad815300ae00d40a68059067e0ccc0f893890e322312003c07b006e054c0168057006a00c40a6833b0112001c02981eb118a40948e8885b10d9022601b833b00f6056c0a9802d00ae00d41d3803104ee11bc04487cf03ca04cc7a540899fd221b201bc057006a05341a28341066607a42564001805a01ec01b815707b601ec0ab8037005a004401a86d104ea11bc001820d038e0c440f381210be6080c6918cf70c8e00047d483f5011232ea101c5f3041a17244ac875f1006202c7c988370682187c18d83f509ba02246b041219c3237fc0908cea83cf00d43778e1b006a015c377800308de080c94d41c78022000c03d8157005a015c01a86810d0e1b4413a81c70dde079c6ac8203802217cc106805704ea11bc4ac88031f260d0418d8651050e07720f3c05704ee119c23741c7838e380c6788e39024302440908958838f08340ab80370b92079c0e391f91a7e34147c083f50001079e2f9880310163e4c41b85f10c3e0fd41a08089063613746b6400380ae00442e4827508de0a5c0f383111c92346475980031c21079e2e48e071d06342471e80038406000c40191f8805b00b40f3829780ae00d413b846f0dde07b20f3c02d00ae00d413b846f03ce1bf40f641e78022183c03d803504ea09dc383829705962462016c035074e00b40f386fd0dde1f3c99182bf867e4b7c1a041f58b2a111a0f3c057253611ba0d8c1e708dd056610d8fca805b00b406d80110b92083401a86d1057d015e01a805702b2039c03d8681074e00c408bc7cf0b261cbc27889031e760b1c1a081fb02a63e7202bc057006a01ec3438f61002217240d883a704ea07d408b8803235a1c2c1668e4b1d3e3ad432383b322410b3601a83a70d0e3d8439784e30de20b344f18e9e859b3a7c1fc8ea683eb00d40fa805700f61a1c7b080110b921b4413a82cd1e2e1bc42e48d411e1e00b407b82be859b39a46a0809123f204867e4812083eb056402b8035002217240d883a7006209d41d981c7101620dc0fa85ed244e0ff448191ad0e1622343238c89058b086c52741f580ae071c404884902b200d403d8f3b002219d41d3803112061cbc16284e303ea278c1e182cd07f21bc410d8cac859b086c65a42c58b2616443678c4c83eb0e9c0fb81f505920d6a107c6ef03ff4c8c3e74159806a01ec13b80110c1e05641148157074e))) (q (q (ReplayFast.packedGroup 6 0x35646a085cb07660bc40fe82ef03aa17741a78d511a4a17b40db870d21da168c110872310860f0c63142ef88de00f417742f188de2504177c34f12ed07ae31f81eb017622120f5c63f017607ac30c828980ee0eba0f0cb6b1afd00ae08781fd04460854177802b051232c47938e351e26078478342ef9b5a36946d08c6b070a35ea144c02b06263af47628e171d72325c0f0c28f01cd043e7578d8f06263a02019c933004211bc0d6810f16d6093c6698d3d068e00cc69a82890112317c0f08cef040a039c6a582098446073a0f0c327042a09da087c021035a24cc2378d0116ee330c1898cf7068e02240f081cf04ee0c9c08741e18446085408741ad88de093413381ac814f0ff42f980a70c4106b673a81e11b0a24cc73385d1128224cc7338089035a32120f0c9331cce17441898e51011232140d681cf04ee39bc18d83271f76380442185f304123e4c0f041ad805e07f411182151cde380472383fd0be6039c05382d30c3d065631c88bd032a06b4501421f843e384a176c7290e4e022c2df42eb820621b2174c46f00ee2a8400983e500ad0b9e08180df81be01ca0b1c349069e0d540b1425185d20b9c14641bd837206f412842dda63a15aa14bc2971a210b6e1ef887485ab3d443e18649109d090e0de824309190b361f892908597166c93642c99d9e0c4c6d942a39ca6361c1898e7a84d3334c6664257803a28fa0cccdbd1be2082463a417f902a20dc407884507fa2be433282da814f0ff44488893108a1f9457c80a70ff104462e385c50b863c4a078ce8b19163a3c10f8e08813f0a8c2f7826304d22f12039c0770519013e23785630ac2157c26f84e10a2a145c28c85510a162e9416a819917520d3c1a38309064e04447b48653171d00fe02780410bd2027c3bc84db225210ec2af84df0a2a154428589331f221ccc26b822100e610944b5845102fe00fc2378725188e2ebc5c18c3f01de1b7c078403f93322c4c178803e82ff1de43ea8c10813f138426d817f009e010449981312252157c2a8800108ba104428c850b02be027c027417f82fe136c26f91d482ff013c02084d7009e24cc02784db225215843ad817f036b08847c8417f809e136c894855f0aa225ac02784db225214542858425099211443ea8c43189230445c28bb10dbe03bc4e0409f89b60b2489440738a2a142c264930280e301c45ce8bad04ca2e5a038c0710c46300a038c26304de302a036c6fb1b6d013e16e808903720b7401c85150a16427c20e807104e201b4088894b057a0b2c000891108de137c27085170a1621b402780cd09a2095c16a82cd0da206d2036c5630abe13840368101013e007a038c2dd007201c411092da80e30b7401c81b909c2096403980710476007a039c2dd213e158c28a850b083a00e428c807310a205fc08092d080e709642b1850b05ba427c01c84e10a3201cc24488de85bb0af494b850b0a2a108c111834485ab2e245d7831317350b365de8c470626306a12bcc3917760c4c60a424b8222095c5ce824b172d095e12b824d18050b2e15e855f0aa2117c28c850b0592057c03e808525b50b262b185610abe14642a8891110a21324808817f017a1162161c2c314510b1e07682c58bfe0b4c0fc42c3a52e0af601e908485470a8c2f7427b99fe09ec69542b98572092c69586d91a5d0ae668186d919fd0a8e5cb825d17150a5e74682691b9d0a3601b886c8507195c13a83ec80373d1c00d887e8503178c01e81d084f7092c6894277839a227c005841484eb25740048a88845f3a5c2dc8d1a845b007455d420f891e42ea106c09712b9080e45088a920d622045ab8543205d06a63b681a88403439c03041f9805225e2070c29101c100362d4800c837f06fc36641f78cea10d20f9c6f50571064e0c9827c83e30e5c26c884b06ca1eb418285be801b00341ea41eb80ee2bea0f4c259122645a20f3c93d1ef21dea0b2c1650ef50776502846502c227ba0e4c1c911c906ce6a282651a2106c60238fe5096d056658e801310c50086010838081cf210440a883710261f942f980470b8e0ff410f861f25ca018a010c793126e247c01c893b01ce0854111878b0f3e05647588937123e00e449d80e7042a088c3c587930f3e0564010825b1c9606c448f80391276039c49b821504461e2c3c9879f02b224cc6098ead1d3e384c608856b24260a1432b41b1923e00e449d80e7126e0854111878b0f261e7c64a815982b20d3c0d88669196506c64998159069206c46aa80ef1e1238dc1478f290bfe3c520d8c1b103661fa44a882671aa235041428267038f484c67941b384ce2ea45d28b8f11c62e820d8c26717462e445d388e3175506665b68b6f0ad505a642283c282b3048413385448243341c1278d54822f1444457410f849e16ec2d98cfb19fe238c62a40e791ee059c2ab893b08de068c19d80e702ce21b2073c69f0193119403dc0770d59008648f803918ae24046628021001224ec4998d0f076634542e680c90b6a1c2c3898d09036e043c11182151a2633a403d80470be60a141228cf50c8a08b444340c9a54e1e4c68d40898442256a03dc94b1266315c9098d0e80af00745704037803a266a01ac471258d00c648481088027007458e40079fc227ca000c035074e00048d78037006a1a0433a83a7029a004c3e7803700f6015c00380010062) (ReplayFast.packedGroup 6 0x444237836d01ce01dc418815881cf119403b85bc80672a7c428893312ca039c01983b5021e0782073c03d02264cbc098409b80b201f401587970f2611bc1a48347153e04a442889331282259403f869f01361194086863b0996039c09e897080b301f401587970f0e1e643c9814d0b2a059c85b8ff90ad6058c54f8059068e0e840438129007a23f4092887f087203148e8412988de00cc22b83c90626078208fc883045223ca087c077023d03ee0a688510252227417240e7a2da043a03ec02b035a05a403e40a78052039a03ec0110f261e5c01581110326250449980a701f6093c2d98cff03fa022410a8c5519ce03e403e40fb805600443c987970222064c4a081fd1266029c6898d0f19ea022410a8c5719d200a42f980e702fe03ec513829f053616c465c8d170ade3432053c0110f261e5c01581110326099c12d81991266250422a85c102d2115c72285b303fa11bc044821518fe37f407680a6833306b40154193832606640d6c169153d06664998b9302d224cc12d82670d0a2664076808918fd064e237816102d200cc0938d19198a0d1c1898d0882d30d24093416188de338c54f8cc106260d3c66a4111838200ac088834f153d04463cb81c10f26097c237402b8f2e1e4c237802b022205841a7825e82c300ac3cb8192822300ac3cb819300561e5c0088df119be2f445e987870f321e4c237834f02c60d240888285024e036c85b8851029e055c63a898f1b7a066402382571081049e43690571221047e237811f1622415c7fe41118222049c766830f1b61049e18a83111b2d04466fa8d770626376a087c69f081901f602383fd005207e403182d313ae1f7a015c12701b6043c03e81fd12661e5c1108215022200ac19d8370822334546778d3d18be07e401482d301cd00ae3c987971266043c09380db00fa088410a8161020604340fe814d08de05a40888349069e071c015803d10c221444b2869f00f627d2088c933022211bc0d69293014e32420e3c933022211bc0e380a7192232940d6831d069e325a0e3d2931dfa0d3c18e8ebc82d3085449987970f0e1e643c98be117c6383c0d68355121215ac71986670db24d3c32f40a787fa029c3fc872302d21f820b0cd531e263abc65882c51c69049e43687930f321e5c093878708aa16a42d2803d02ce16540a68125122242147fc887f14363fa49b8815b08f649da093c46f1222415c1a3834902c209a2092c89d12ca2a0a087c7930f2e0044087803d0f2e00446a58793029a3aa40d6834900363c0c4368851075a2594180410f9a963c9c2378dad06263b14754834f035901f63cb80111282043c03e8d4b02da36b2087c0db20c221b203ec10f04ee3fe419481cd1282214403e886d0d3e0a24206861b033d043e44f85a712b6250449987970f2611bc1348125024e071c14285ff03fe043c0198211121a254c44c41ff82da35ea0e3c46f128209a444f85a7039a00241228161835a043a093cf131b4a0c4c75e4125996231ac1898c96822f023c059409b8fa63fa43ea87990f26045c9ae83bb0fa6003c06d8f7b029e00442378077013602ec478863b11de23ac4f985750a661cec2fa840d0356461c040881713fa125c71293370b124dfc308871d10f6214c10786d30dbe197464987e100c9045e03b811724ce056408b846f15420aac091863b0d5a0de419d83ae822f3fa43e940ff803a2742066c01d09d50286093852080b703fc050401180b61be4008405ba222004600881c705e10046008886d00b60db4049cfe91001016e4888011857e00443e9805b068a0d0410e90790199016e00887d32222071c08b805b0c6a17ec2fe83051d75016e08b80110fa61f540498161067608740a981570f320bdc307807700b60c049ae840f20dd016e0a682e92022418c092805a82c3183c408833f001e42cc03b8300812700443ea82f709f6183c0b08aa080230bdc0e381170de61be400887cb070207fc19f862905de09f2008c6ff057e045c3e787990022214408b82f7057e1bfc3e787990022024c30784fb00ee08ac0ee43018d3e0772008c595029a0c041a28341043a18a42df81670732004428b87e886034b7c83042bf85ee071c08b814d0b6a40942e787cf0fa61e1c37f8719118e0afc18043058692064a180c34103260d2482b886c85ef071c7c1879307021f543e780010de61dbc1a4827c85e7234c12142ef83de0d3c81242c98c76129c24b4257979e204a0e3c223068a0cfc0a181c70de607fc104837e838f088c31e803f044648b4412419f80ee056208bc60f022e0586271846f00ee058400981c6819b2144066814b0ed1045e12b85db0bb2175c2ee82c9068a18bc10e87d30faa1e641778f7b033e405c08b82f1869e064a177d0b310a10b2612b85db0bb20db430782c90de607fc3cc87cb26ba01dc0d78801031e0772164c7d30faa003c55042578bb61764307833f068218bc3ea879926ba2a84237807702c20ba40e3d23503b901ee237886d0d3e01ea0dbc52d04ae1d8a090ca79058e04846aa81b704ca355c69989090692008465f8d3712660bc417782951a8207542ee8d51011208540e38c62858f099c131824d1dee39dc23780211e660b1c01e834f05910b1e13389331e2a07540e685dd1e52022410a8cb3058e38da0dbca790242355436a864304ca34cc23780211266)) (q (ReplayFast.packedGroup 6 0x11bc1b685750a66063c086848b0b1221ec43e8ffb10ee0dfc27387211fd64d84003866a800742744f9400180a6000c48980008007014c028835100420e04025802f000600443648c01021a040c83b8473046101461c080530f3a014203dc87f21b10086000804b070200443b6802f0006014c3648c010042244c028835100f90146001801100a211ba017c091005e004403d80010072252c96d8f911ab20d140ae809309fa047c05c4093805e02440088ccf00f600047c88d4112963564272846f12ee0d1c0ae90c709fa039a000c00300220002048c157068a01ee0018011044200061298000805f00bc001807b0003000413e407b805e000c0088252805f00bc025c07306da0fdc049886c805f032401c822103a617047c892bd00f6000484f814d0022036c02586d1005e14bc6dc81290202110c794816d1b6603ec44a808103d500be03b80910002004406b8129005e02ac3f687f1108e1f6c1e080e51e5218640db40e5802211bc32286df1f1e3cba06bc00100060044092404b81b601dc1108f91007201ec000909f0022039407784cb009614bc091404b8022427c01c807b000208847c8807701ca040406d80c900963c5406b8d6881df01dc45e801d0646280a072c70908b636e458240d7924e0a2c40d404b81b601dc06480390442074c2e085a51f2201ec0008011005e012c2218db9020205b46d9815701f5012e04880ab0fe21fbc3ed882905f20a141438a4f009638da064c0390442074c2d28f9100f6000484f8003002239cc73b8e4b019239a436f802f01ae039403b828d020235740cb90031c0a1fbc2848829050a0be2072c003002203cc72540d78022000c7258e73000239dc36f870908b6236a064c003002200e403d80011cee10ec22084431cda47dc734407b922e014e001801102423ac429a8d1a80a30a8c4bb824d12e900d635e846d01de1b5a00dc5851175000e01a837f0036000c4ee401b90a2000e01a801b0e5e08ec138814d0022000c02880a11ff20cec0ab88f305ce014c1b9405180063fe401a801b06920d3c00181430e5e136c11b82710582004429e833b1f960ce44a6817f11e605b423e4003869200d411b834f04e2004423780c901ae000c410817f04aa01ec09f8077090a49140b6828f1af9000e01a801b0e5e240c0648dc7067e035c001822703fa0d541a7811909b6138c11d8271000205340088faf01420b9c0288c4b1766078c2218c3a81af00d400d8903067e08dc10d81fb00a60b9a001c035067e09c4001822902aa01ea064c035003600441a49107129a148c397853d09b608dc138818100f7006c1a4872f0a7a3d1c7a0886c809f0a540bc83ad13d100d600d893700360084008817480370d5c008804f04e2006c01a89bf20ba0e0201aca290036013c138893306ae0d3c1a4814d002211bc2819057006a417482f85e3120e0b544ba833b04c2032434f8250806b013c1c082708037013c138835706aa0d3c0a683810036244c483891704ea36dc3d0800900720b0c1048a2916f244f4836856b10ca1e348d1803512a9006e06b804f04e20e0400883570f4616141a4814d01ca250422a803d025a0cec00d815b00f503960278271069e004423782c712e9035e02782710022048468d404f869e0d2406b804f06fe08dc1b8801108de079417a833b02ae056c82b88f3024e39641b9869f01ca136c7e5404f802211bc1a781e505ea0d5c1aa8381026604b426d858502c6013c428413381ae00441a7846f05ea0d2419d815720ae23cc0e18bd7030d035e1a7801108de0bd409981530682055c0c3407b80220e0406b807b01cd061e1a7801108de07b40f2835706aa0d241c08127030e41dc08681030086199a0c3c01114f1054e1a78349046e0cfc1a08153044e08741a78349002211bc0f6846720ae049c081810d03e602a414782931e15054e1a0801108de04cc17a81e502ae000c0ad81530426040c09341818b260d04008815700064e8c10982ea82ff00442378d2519ca0c3c66740f581ea217c8e041698a221f620b0c5df0c9e1a4a0a0c077089504c6090822e825f3a7c1318d4082533c5436f8f10824b3ac468d8e9f1c9600bc048823508860712091c3b10209047e2ab938c82271c9c39485be8223098c62f410f84ca09bc62b40e99d223bb436c8ef281bb09ec5fd8bfe81370ae412686d904c6396a044c6dd0dc63a4203ec043021900c60188702805700e448b401180560044428402b93ba00461b6809300561f3c43680110d3e18ea008c86d00560e04000801100fa022435991de811300ac3ea407d80561f540c7807713fa00ac273886d070205342378a050e420224232807d073e08dc3c185f904924a6405f80a0811311bc09190d1092a163a03ec53313fa21b400084db0a7a01f44b8842b091e470c43c887d20d621dc84e89f32646050434e80e880fb4d349a885830e9e48aa015c02b06fd016609f80c32022061c081404f83020d02019c4a7025d00ae088802b0f2e1e643c980110066157c26d826d1266117c15e8089009e099c37283e3180d00ce02c885101ba00443c987990f0e1e5c03e80590056026c019810f022211bc1b6896500ee056405d883108c9043e42881570206047c4c7920502c503763c987870f2e00ac02c809b00660d3c088846f021e03741338160821f24cc3c980591726) (ReplayFast.packedGroup 6 0x98c64a821f1d5906fe480893304121cbc2c382830bce1e3c22f87310e261f4c1cf81be841306f4013878f071a1aa495d4207888609bc1338136840b121c16680a0840323fc4a0893b03c1000600087b08137000404d4131800204c20ffc0010495037600080dc813f000404f41fb80020b720fcc0011729072600081c883cf00040f341f1800207c20f4c00103d10596000816483e7000449041ed800210a20f5c00109d907960008bfc83c7000420041e1800213020efc001048d074e0008366802f000400b41cd800225b20d4c0010351071e000832a838b00041f741c3800223920e0c001059d00160008004837f000437341bd800209fa0ddc00117d106de000820081a7000406941b3800224e20d8c001116506b60008924833300047a7419780020a9a0cac0012011064e00084d8830f00046384183800219f20c0c001128d05fe0008b8c82f700046f04179800206fa0bac0011a5505b60008c2682c70004612415d80021e9a0adc0011c3905660008c2282ab0004693415380023b8a0a8c0011ca904de0008e8a82670004610412d80021eaa094c0010f49049e0008ee8824b0004749412380023bba090c0011da9047e0008b7a82330004617411780022df2081c00106c903ee0008e8e81e7000470440f180023a32077c00118b103a60008d0a81cf000464540e5800238fa070c001190103660008d3281af000477540c980023bc205cc001194502ce0008efa815700046b2409380023a5a048c4831b25023e1318267004502360878c9080fb0004011866500fa1b7c078408981120004046817b1a51023613781b28113008c75182631a8901c6000807080fb000469582670fa1019600e8af680c701dc00e8b0880c3000403040598d361ab2026c2ed067d012603b822c805300045f3402580024a8a011c077004a008c146402580020094748402780020962012c0f31a59008e00080251c42008c0fe8026804b008c10a80208047000402480231ac63a440148ef30532009402680e90305013600080490046358c74880291de60a6401280591c42018c650804d0305009e013826a80c700040118d6300923a440148ef30532081413c4059800201240118d631d2200a47798299004a180452787bf1942378c10582788093000413580011d2201247108027040a081c650909f1dd9013600086db25da3b9a013c0011d2200a47798025009a1b6c0748ee704464bb4013404d80023a440118d6300523bcc9108f931046036c14c807705f501260008e91004a09641578ed90092013402c83ad148101660118216809b00040148025009901260008029004a0124026c7bf01d1012600081fd1d2206f401280490a0a3bb41088ca112ae01640f54049800209641578e91004a012465082110f7e3bb2024c001037a008c01280390102216c0ca4029800200840148e21004a096430382b31eda142497f4029800209ac011810300520094112883c8053000412c80011dda000474880231ac617c440987f50522012401280db1a5a023c07080b308c605e476c82b70d961ef477b40278206008e000802501b63a4401481011942096403e802308fe07cc2b7890908ee3db42f58eed1db2388410883ad008e0a3c0ef4023800200a40808ca11a5a008c1358e91004a036c779802701d217743df8e21009a05449c98d9c809b08140238293101900a600080291dce3a44012865f0db602247798eed0bf6283c00080291dce009432f80891dda104c086402980023b9c01380891dda3a4436d8ef30bf601f40128c290fa61f547bd87bb1db20eb40ac80bb0052031489f82588053205c16488e726f9009e32f8025804e00a40838029004e00940498929009a1c0a014c00100523b840138ca10126036c26680ab1dee3bb437b83fd0b8e3a447798211148e489c44987e511f20192014c001005101360008259243e041a013c001012609ac01c81cd000200940dd806301261334026826b011a225474881011ac6009c67c804f065a3b62013c001004a06ec0318093099a0134135808d112a02440138ee10202358c12c8e91055e08e476c83ad02f208f429e80a1129613f2031c00100c61c0c84f826a80c70004012804d012648c41598258804b00040128ee10053024c7c8826a804f00048fb826a804b0004710802700023bb40128ca10126024474882070052358c0808d2d1dce10fc03b8a3a805300042e386d101b6012414885f10c3a204c3fa8d2d0176045a013c00104d600047108025213e3282012c001004a081474840258002024c048802500c60fd40138ee11efa09aa013c0010da2036c0fc83fb1dda02ac7734025800200a401380251dc2378c6ce85e925dd018e000804701261b4406d80630fce20dc05c8eed03f204dc7708f911bc502e600080db1dee00043798ef303623a42049c001012609aa055c0010dfe3bda049c0010126000404886d101b6088c10a8eed1c4207e4770912b1ef9024e1108ca0812300041358001016a3a444288001029e132c77386d101b615c406c81fd00fe32841118eed07fe01943f2882900ee0bf203ec0011ded014e0008218809700040258dc280a30834084404b80020a5c12e826319b500be1be81ca80430004135401196222c1c2478b00800300041b68801000200449d1400180ee067c2be819f000201dc025802f0022)))) (q (q (q (ReplayFast.packedGroup 6 0x343e940f181e203ec1fc8136819b084c06641198daa1b4c07d400188420004032410b87fa019207bc06102fe027c29340f58916128c0c94045893e011458140d380ee27f2033c39b0ee6052c0c2905701a605e40e08344809f197c033801d031e214400187770cbe00740c78003032a1ff4265857500ca4cac464839b264627f434e846f092a06c41bd80f1009e0482033c65f01c6019c0ca81770005019e3fe80e30a6602ec4f9800300ce21f443b936108dd038e071800c80cf02ec2b9865f10a223b44f9877700ca478c4fe843b0892019c075c3e508dd038e1d0865f000e198443040d981d6036407180f71abd03663d98d6a80b7016c04440c98e06242401340b39dfe0fec780408b910608a409d407580ea024c3418933043101d60a6808b11fe00840a6808b11fe01d42f0867301920182045c0b30d4e19cc03a8fb90e86022a059c0b30cfe17a401040b380ea02cc064c5690aba158c2ab89510d6a1232059c93300c101d6499821b00e902ae2878fc6812724cc010408b801a21b203ac17f0042027c227405989b600fc7bc405591a247a2003c01d0771000e009885110da18ec5af800700aa000c09d805900ca14c41e8887d10ee04f44ff8585067627cc03a865f033e427438d876d030600b203ac5850a7a01941e8887d09421d640cf405990da214402a813b00fe004c003800316be14fc19d89f3116e197c16486ad13fe161431d8575033e1f4c299873b0ece470463d8e2510f61c6c3078853270604b485e83bb0cb6083c4fe40558c7621b4428801316be001c0018055000e15d43e5819f0cd61ce43a689ff0b0a01647f7861b2116019202cc8ed091e12844fe8065035602041e786f32186120202ac01310a221b400380030cbe0b2432f863b0aea21440cf87d30c2e38940ee800f13e5000e43688510ffa1f54001813b2116067c31d801300ca225c43e887716be1c849a340038c76067c299885100260154032889710fa2d7c19d88770e42000a02ac8510c76004c8b9833b13fa27cc247882b16bd005e00e8b2080270ec4581400788de0534003801302de0ddc00b8055216e3fa472e905704562c8458483830d4a3fe43448741136a02b472e8b09033e141c8998b110eaa22f40cd860f074e4ccc0324055870e005e237801306ee05bc003843b029a00740c7876d002e015432f84a700b227fc2c283cd02ba071438d808b033e38344f940599812067a02ac0810a7e13341d389610cc21c2408591350b0a2aac945909112d2015200bc0650a621db421d83d121c221f44ff88770b0a005c0a489610e360874001819e8027001c03a801d031e004c335805900ca067c1e8887d10ee21e483584a101ae1ce4849813b00fe0014262809280b310ec0a6853f0102001426680d7091e27f42ac81ab22e60f9c316886b251e107c0dd915e802704642378773015614fc04080050026133423280d700b2123c0a18749215a27f2055c43b00ca14c41e8887d10ee02ac007814913e61c6c84e819e8157054c2324075835e3fa41c3403381020192003c46f029a1ff41bd8033000e06bc0cf872102ee02cc31d872f0b560032003c03308de1ff41bd814d003a063c03a8a09033e14cc39080b325aa240c00391c307a227f403288710bb206aa003c72110fa21dc84e800680eb063c00e837b0afe1d7403a80ab00ca133406b85972132067a055c37b003a12841e880d710f21314835809388d227f203ac05d01020194250853107a2035c43c887b10fa1314080906b1ff621344fe80ab01b2024c3c091250832100a019c46f0ffa0dec019865f035e0014400818f010219ac27380650a6203d2019c65f08de1dcc113800500fe01d4040813b00ca00cc30c80d701923fc425c81ac844f0dec7f49242843b003c04587d3038906c624a91408327451c0324135867604ea066c1e30dfa000201bc2270191009600e8478802705340d8400d80ee00941d280cd006e072c5aa80131fd203fc06982ff07420194474861503261a7410e86c3018a003411590c5030a082c02b813500661cec56c8321115a22d441988a5063e0a3c374421d80ca064c34e88e900263fa407f80630b1608ba0c9c8e900263fa407f81670ee642cc811821d00ae0314115835900c503361d09057033a03fa012c0250459017e09d80cd00bd00963bc93a50ef200941d0819327464e6443086f70dde087c0864025804a1f5485c80c50e8d08be7fc8056845b059c1d090c71221070618181c9017a0702065c6a3092a140441788a10a8641ac5ab400d8742059c3b9937d085e2d8428b84e109be3aec06586b908ee0032032c077072a019452441879fc24cac3ea415387ea10ec1de818702a5084e37c86fb042505d61fe81748457007454a42258faa001210fc039004108761d4910f0f91086e3b9876d04331f3c01442179c620ff471440b9993231b418580b881230244049421382a602e41fd80d6835b42440104055835a0152104c0210412009a108c07704220414109896e8423008421d82108427008405a820b0423110410391a10111082e00e8104841304344878030834715dc1a1416182c2068c49d416180520184010878f02c106fe2778118834724044998209037e160c29481a30506144c33841bf920224cc104891f007210ec397858705060a140df800504460854097c12f0ec2) (ReplayFast.packedGroup 6 0x314035896705cd00f600881bf0a4e06f201cc00b004a178c0a68011021a0424028803912ce020c01a81f9037a07fc4288785018a02dc430800d02fa021c47d40318bc636dc8f7833701b9002e85b80250bc6008c018800b037a21443c78965006a043437e81e9126607ac55040318a1614642708851006200d603f8966806305340af803d06d1008e008850d0a3a156c01581f30045002e0128907004a178c008802b05ce242412180df021a053406d81fd122e002c020803d00ee088c01886671b6e0d7c368866f0dfa11bc03280a3222a024437080b88063009448b804100020a1421d86830fa604ba012c011013e05fc01080610a4e12ac01480610042027c008817f0a4e2144012908b0eca1a0c37e806512e20384025402580c20084428809f02fe0044293865f004a00d4014819f0fa61afc018403580c20084327808101f2037c04540318042019498a861502f50096086804b258202041df402382be2142008c587004600d4008805b0aa6009c24580310212009432f4011806a16142c3806d2252008c487801100ca000402383fb011a043c0884047808e023c1378e9c802301b402d85850b0e44a40118553002245b432f819f01264084076401180da243c00085dd00b600d42c285872252008c245813b03a204c40138107007a1e4403e81e101360044580804705be10f468a405b806a16142c3806d0046122c039807b121e016a03dc073011201942459129122214fc210841d010a0f9c10080ce806b16142c3806d0046154c3ca879b00f601cc044806500e644a424581bd1b6e029c383936b121e18cc1408035019d029e0de890901b1022625784a5020901ee03687950b0a161c89480230aae154c03d80a7044201942f181bd1b6e122c08381251212083433b8629154a030c15a81f101c2022405940a780da1e540d94089820a125c2bc83930b3d01ee2c3806d0f2a06f46db8585225245b40d9406d80421e5401440258126242406280f512e1008e03680210b0a161c012806d0112155c09880a70f22087c1ba8101225206e4011820712e22c0403d8a1b02560782011c1710045029e01281710001026e131826f02e6363a036c795013601b4015802881371e542c28587225200a2036c7950052009400082630f2a02242c38e9f013601b40de409b804a000413187950112161c0de8c951d5a36dc1fe8065099a026a044c02501121e5406b82631d4d009605385870b0a01dc0109129008e009432f80bb00460ddc55d80e9803a039205dc6650025011e6878d3d04ca0552012c19f0b0a011c0538089099a01dc2c38025017608f2053c0470b0a161c3ca8d49037a00a403691291b6e178c6a88d41099a01941fe856518c5011e2c2858700e6029c68d8d49026206f401482e105a21e6c03691291b6e04ec6ac8d511a821bc42e28d57044208546318cf307fa011c90a9211244d029e03985850b0e1e540108089122244a405384d501d2256c29f81cf224503a629f80850446448a053c5850b0e1e5401091290dfe03a468a8d3d1a960b84168813b0442085462f80a719dd03a601080e905c2099409d8221000103a6074837708dd042e69c8c5b1a86108408540e580ee039208cc0770ff9045e90e866a81f701dc06640f38892079a059c0b3194d03be03b89f281db197c05d82c881cf49f443640e5831e000a070c3f502810336027819e81930df427340a3842e31f2002c7cd0009026e076807281270f2c08284910fad002607f89c28003028c00080230192024c0048065019a04c404d934f04221bfc0ba81548137000404980230cbe198c04d855502c202ac0708077163d038600080230cc6072c0c784e68157161c096409b8002008c051865f0cca033400484cf047e0b9c062897280fb24248a380c70cad0026051810d0146133432f80a30986133404980010042009c011800903be073c14281191eda01f2004c0a30986133404980010042009c0118223042a046403e8655050a091427b800903a9024e000809280870034043400180020184066809b24d2026c032800101c2037407d804307fa02aa04dc001019a028c26680610bc6132431583f501c2037406d865f0136039c07780e480a7014c3e940ef80c208540e940e1819a000403080a30df6038407c85ad0446298a070c0cd0df600043a88060819b043405140ab81de0934070404382aa09340a84001814603cc0218001020e24fc499808a808702ac07980a3029a033409b845308a213240b080650246178c4af8785023e045c293804306ba0bcc3e9411782da05641fe8116823f047c09983fd02c5048e05180ab026e03cc1128453024504de05180ab019a03cc34b8db70f2a048e07b898f0115033600280ab81e6028c0558125099a048c03280291efa0332092c10712121c1a055c0f301461bf4000810700ea24fc05540f98bae1bec26491ee81e70b9c051810d041a175c48482430df61f4c00240a380e6028c07c80f300e5028e05180ee8247114437d86fd098e078c03241198232049436f812281f7039c09b80fa81e703b407440c981ce099c07740ab820e03242f083d70dde193c1068699018e1db43c78795013a02ac7be808a8157041c064864f029a05a405585bf0e32126444f835d02fe15aa072c0fb01e60394092823301d1037e4c782b101bd04de1fe81368243)) (q (ReplayFast.packedGroup 6 0x3f843778066801b001c36880fa800f001c00c8575002a01948f18879201641ac24a83e108c61a9423592811f6a02c42a5800d00aa132c008401980ee0e1c00bcff9000100560008015033e05dc0d3401580ee00740d0818f13863e9c0724011852a0a841528ea51c8620e4705400d8416125a003c077002e045a000c01900ee0034000800d003a21b2000c19f009e0aac00d873b001a15d400e800700020054018866b1f664c2c24b877700c9003619f8015055618ec09f8077125a006c006807300fe4364808819f017a23840758b10801b0004155801b00ee00445908391001a233c42e863b000e005414e8b150416019426380850c6610841e3802b16210046155863b1fd20052006c6a51acd001e00c865e8003006432f800100ca003401c82ab002a45cc09d853f050a01dc00d81d9000e0eac0188c350f9e002c436894f0005001e00a91730276076403b8007002e22e43a0839100e60b5c0118011033d008e17180290d3a0ab2008c01522e604ec03b8007117201cc16b8017003a07642c8853f050a082c05280230022495c6744011918200448a4402382760b5c1c881d9050a01dc08c87cf186e2c4426d92e71c25003600a800100ca003406082ab1fd2008a00dc07700ae03ba006c0190fae018c010400180020fd4006807700360e1a012c07f00e5006e000801b07ea003400c802180ee0334436401b87ea003403b8116801b01dc0068016800300e400c87af04c2009403b8057002a001c45c800100e600742c883f5050a059c010876d032e067c02f802d00de01241f28b110a7a2f7c00d8437014100b603b8007117201cc0b3819704160294165819f0eda0e9c0fb8057027e00742c8804907ca2c4426d853d030616145ef802d022607341ec938b086e18a430480270216199c10240218f5e009400e8035023100060398391001600bc1688001023216043ae90db11963fec8b7892b0416196c25e80750042243c078402587ea0aac31d8531004a039401dc00b129e21b2012c0ef07221d0431d807711da1ebc14283ab0032098400a811906c2000c436848b085e03cc86980250192045403f815b03b204ea01cc7d700c6192a00ac01510a2006403b801701c6244200ac851003201dc2c687af04c2005402b80ff000e018c09c874107220fdc03980c50072046400583a7033e14e401d88cd0f721ed434e854923be229c30782da807700643d7826100160e9c26280c5050a20d4458813b0392106c0a291d0802b214403b80ff10a2007434486a500321ebc13088510e820e443dc88cd119e21dc41a885d116204ec01c811900160e9c0cf819d1e864a0c07e80730e36183c0eb812902ca082c892806522da020c00a808a807321443d78779003a00d619a846e80630e441c7866a805302b40578f5900c50066014811d003100ae03b819f003a0f9455d401980ee00a40158019002e31cc466883510ee232c42983910da200c403b820b0afe1f4c00b819f003a001c2ca8049031a410c0b3811916221db4283858517be01cc02280a503d900c60cf873b003a01dc4e881391e860c7c024830d035d00ae00c802900ee005c0cf83910da21f4c03b8017003a01240c6843312620462014c2ab10a218ec0cf8533004615d400c80290916162443e887710da13247ae80648053006431d85750046067c15d8028804b002c01240298e7618ec368813b0bea4dfc436806501a600a404082e30a7e0f9c7ba841f0bb62042014c2d9097e132406980cb00c900960648000804701dc001401980ee1a2402b818f01dd005602091290bd231e426b8f91002a3df429d8059037200441a0877f0032071c0d4855d02d6219c0a383ea803306e4005827303de08ec11b87a907d23f1c88581470dee291486040158022010402c91291efa17a463c801500321cd4861802709120b9a00cd15b0e4e0c1c0dc800b0cf21e24402863107d22de439a90c3227a0b9c00f8215012a49fc3064015a2523d8402085e918f23df400580190eda04b40ae8679074e48b499480150fa5006689480410bd231e47b081b90022028400582e7012e025404c8027074e1db40ae922d17bd004601d8011003217a48948f7d18f202141834019802200ec00580230bca435c1ee8085029a006433c804c8047004400c81db02ae13ea008c011036a006600581c280234d54205803b03b600440058679029a044c29d84db068a0d0404181f5032100460a6853b09b6002c1a08869003220ec428400b8046002c01085650016004401085e70331002e011802b0016009402980288017002c030801101ee09040bf809f0eda1a0c0128167073a03440fd400b80161bf4014400b802203dc005803109a239840124031889a027c00580e6804b21b4005c00b004e01c400880310b2a1db4096802502c200d40b3856b0cae02745db859c806b002c0128031024204c2012c76d00621654005802700e200940088209016a131404e93008063002c0128011033221442f38035004711bc1bb80008017009400580390046132425f80430bc6214401a82e724c6245a011c039001600942f180110046133401f91ef1b6e1dac32681f90ad6059c03c8916804700e400580250bc601947be8047004600f437e865f1b6e2144054803505a600040f2874507fa00c2023c0250bc605342ca803d0dfa47bc6db84cf0c9a) (ReplayFast.packedGroup 4 0x440184033833a062431d8035029e006c0d140318faa1f3c35a80328023062431d8011006900360068030806b00044514033803600cc1d490e48033006417340338752006c0c24031821a01ca017c10900e500360068072800f001c039402d806601ca015c4cb00e500a625f80728047031c039401b818601ca00cc0bf00e5005e03480728017002c4a24015800202a2008c00b125d003e005868e801b1324032400781060192000c0770556005c4f7800d0232280400380d30002067c0c38533213219aa006c00d0556005c003803b01a5003603b82ab002e000a003c00700020e640064007800e21b400790530001003e142800708c6005c06a400d90da001e00c801d01ca006400e8077000e197c0c788ed09361a8c0008851001a046400780650406140409a400f8286020429f90f102be2a840cf811b21a1003600c801d10a2118c00382850022409c27b800d0002002c3b3868f001e1cc40554011801a4c8c000400d80320074003865f09361a8c23182850d96003403280e509921fcc093400d800e197c00c818f003a19ac23182850d9601dc47788eb093615d43518f6f07c2478c0d88203261621e439f873d20d6402c94087b7085a0a5415486e90c26222444d800d0f9a3ad2006c779001619b2003c077000e00341c380012646))) (q (q (ReplayFast.packedGroup 3 0x26000801d00160392003c02d001900160038077000a28d40044015855618ea002c005002300040cf8177001f12ac31d400580ee0074002853d1ff9001600e818f08ca136c00e80e50b060f4c03b818f11da06940008005073e060400790c30032007a007c58309b60e7c0c0877300160f4c00b886701420dbc08140058002002c2c180050a520862002c00100160f4c11b80270d0e046423781b706f60094002400b801e002a000c00100ee08ac00a40078342062431d80110232001c1bd8048800f00cc0cf8011033a00c401a865f044a001c30a8036806b00d40ce8031031218ec00d8409100100c601a81890c76) (ReplayFast.packedGroup 2 0x2a006c0010956005403b8009023200142bd801d031e003c504875d001a197c817887b0c4a3fec516819e801b069403b800d002600ac017400f834a063c00e8077001a004c0108a29003a00142bd8077205e21f442682e7005e0174012802902763f3c4fe400d887603a4008400980120042005c18b001d)) (q (ReplayFast.packedGroup 1 0x1dc31d8003034a001a002c19f000200340058023003602b40048119000a15ec03b81770c7627f48f1887910f641ac3128ffb0ada479a005c001034a) (ReplayFast.packedGroup 0 0x19f000205dc25580051452))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27236 : (runProg 6 (evenMask 217) (s27236,get4 s27236 0) p27236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h70 h78 h88 h90 h92 h93 h96 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R (R Z5272 u96 96) u112 112),Z992,Z992⟩,⟨Z1858,(R Z6448 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z7497,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,Z3762,Z185,Z185⟩,⟨(R Z1146 u70 70),(R (R Z5500 u112 112) u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2043,Z6809,Z2043,Z2043⟩,⟨Z2773,(R Z7639 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z386,Z4312,Z386,Z386⟩,⟨Z1278,(R Z5762 u96 96),Z1278,Z1278⟩,⟨(R u43 Z2212 43),(R Z6967 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u88 88),(R Z7807 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4796 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z6012,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7218,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R u92 Z1029 92),(R (R Z5304 u112 112) u124 124),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1886,Z6574,Z1886,Z1886⟩,⟨Z2652,Z7535,Z2652,Z2652⟩⟩,⟨⟨(R u14 Z255 14),Z3826,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1162,Z5566,Z1162,Z1162⟩,⟨Z2060,Z6852,Z2060,Z2060⟩,⟨Z2796,(R Z7673 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z475,(R Z4558 u96 96),Z475,Z475⟩,⟨(R Z1384 u28 28),(R (R Z5782 u96 96) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2239 107),(R Z6988 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2959,(R Z7839 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4866 u96 96),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1614 93),(R Z6070 u70 70),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2496 49),Z7268,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z5378 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1959,Z6684,Z1959,Z1959⟩,⟨Z2681,(R Z7571 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,⟨Z1194,(R (R Z5616 u90 90) u96 96),Z1194,Z1194⟩,⟨Z2081,(R Z6902 u70 70),Z2081,Z2081⟩,⟨Z2832,Z7721,Z2832,Z2832⟩⟩,⟨⟨(R u107 Z547 107),(R Z4588 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R u92 (R Z1462 u90 90) 92) u96 96) u124 124),(R Z5823 u112 112),(R (R (R u92 (R Z1462 u90 90) 92) u96 96) u124 124),(R (R (R u92 (R Z1462 u90 90) 92) u96 96) u124 124)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z7021 u64 64) u70 70),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(R u43 Z3018 43)⟩,⟨⟨Z883,Z4899,Z883,Z883⟩,⟨Z1754,Z6296,Z1754,Z1754⟩,⟨Z2522,(R Z7411 u88 88),Z2522,Z2522⟩,Z3258⟩⟩,⟨⟨⟨Z162,Z3690,Z162,Z162⟩,⟨Z1108,(R Z5439 u90 90),Z1108,Z1108⟩,⟨(R Z1995 u70 70),(R Z6728 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2748,Z7607,Z2748,Z2748⟩⟩,⟨⟨Z356,Z4068,Z356,Z356⟩,⟨Z1213,(R (R Z5667 u96 96) u112 112),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6943 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z7778,Z2856,Z2856⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4702 u112 112),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1513 93),Z5859,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2323 109),Z7125,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z960,Z5204,Z960,Z960⟩,⟨(R u43 Z1789 43),Z6386,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z7456,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R Z5276 u96 96),Z999,Z999⟩,⟨Z1864,(R Z6476 u88 88),Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R Z7503 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,Z3769,Z189,Z189⟩,⟨Z1150,(R Z5519 u90 90),Z1150,Z1150⟩,⟨Z2048,(R Z6817 u64 64),Z2048,Z2048⟩,⟨Z2777,(R Z7652 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4352 u112 112),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1304 u90 90),(R (R Z5769 u96 96) u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2225 43),(R (R Z6971 u70 70) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2892 u88 88),(R Z7814 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4821 u112 112),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1580,(R Z6034 u70 70),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7227 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),(R Z5310 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1890,Z6586,Z1890,Z1890⟩,⟨Z2661,(R Z7551 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u14 Z267 14),Z3831,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1168,Z5575,Z1168,Z1168⟩,⟨Z2064,Z6864,Z2064,Z2064⟩,⟨Z2816,(R Z7678 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4568 u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u92 Z1389 92),(R (R Z5787 u96 96) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2243 43),(R Z7003 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2989,(R Z7845 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z794 16),Z4872,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1618,(R Z6082 u70 70),Z1618,Z1618⟩,⟨(R u113 Z2508 113),Z7281,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1096,Z5391,Z1096,Z1096⟩,⟨Z1969,(R Z6698 u64 64),Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z7576 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,Z3881,Z340,Z340⟩,⟨(R Z1198 u88 88),(R (R Z5633 u90 90) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2088,(R Z6910 u70 70),Z2088,Z2088⟩,⟨Z2836,Z7725,Z2836,Z2836⟩⟩,⟨⟨(R u107 Z556 107),(R Z4604 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1494 93),(R Z5838 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),(R (R Z7026 u64 64) u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z921,(R Z4953 u90 90),Z921,Z921⟩,⟨Z1769,Z6314,Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R Z7422 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3263⟩⟩,⟨⟨⟨Z172,Z3710,Z172,Z172⟩,⟨Z1112,(R Z5465 u96 96),Z1112,Z1112⟩,⟨Z2018,(R Z6747 u64 64),Z2018,Z2018⟩,⟨Z2756,(R Z7617 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u16 Z361 16),Z4120,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1217,Z5672,Z1217,Z1217⟩,⟨Z2177,(R (R Z6947 u70 70) u88 88),Z2177,Z2177⟩,⟨(R Z2865 u64 64),Z7784,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4716,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1517 93),(R Z5869 u124 124),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2327 109),(R Z7157 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z971,(R Z5225 u96 96),Z971,Z971⟩,⟨(R u107 Z1818 107),(R Z6404 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z7473 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,Z5284,Z1008,Z1008⟩,⟨Z1876,(R (R Z6490 u64 64) u88 88),Z1876,Z1876⟩,⟨Z2633,(R Z7510 u88 88),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1154,(R Z5544 u96 96),Z1154,Z1154⟩,⟨Z2052,(R Z6825 u88 88),Z2052,Z2052⟩,⟨Z2781,(R Z7656 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z420 1),(R Z4404 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1316,(R (R Z5774 u96 96) u112 112),Z1316,Z1316⟩,⟨(R u107 Z2229 107),(R (R Z6976 u70 70) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),(R Z7826 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4839 u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1590,(R Z6048 u70 70),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7236 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1064 u29 29),Z5333,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u109 Z1924 109),(R Z6599 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,(R Z7560 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,⟨Z1186,(R Z5584 u124 124),Z1186,Z1186⟩,⟨Z2068,Z6879,Z2068,Z2068⟩,⟨Z2820,(R (R Z7684 u64 64) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4572 u96 96) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 Z1394 92),Z5794,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2247 43),(R Z7007 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7850 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4884 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z6098 u64 64) u70 70),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z7288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3229⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1100,Z5404,Z1100,Z1100⟩,⟨Z1981,(R Z6712 u64 64),Z1981,Z1981⟩,⟨(R u113 Z2718 113),Z7584,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z346,Z3885,Z346,Z346⟩,⟨Z1204,(R (R (R Z5644 u90 90) u112 112) u124 124),Z1204,Z1204⟩,⟨(R Z2099 u112 112),(R Z6933 u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2840,(R Z7731 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z576 16),(R Z4632 u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1498 93),(R (R Z5844 u112 112) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),(R (R Z7030 u64 64) u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z932,(R (R Z5016 u96 96) u112 112),Z932,Z932⟩,⟨Z1774,Z6334,Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R Z7429 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨Z176,Z3718,Z176,Z176⟩,⟨Z1126,(R Z5469 u96 96),Z1126,Z1126⟩,⟨Z2025,(R Z6781 u88 88),Z2025,Z2025⟩,⟨Z2762,Z7625,Z2762,Z2762⟩⟩,⟨⟨Z366,(R Z4216 u96 96),Z366,Z366⟩,⟨Z1221,(R Z5753 u96 96),Z1221,Z1221⟩,⟨Z2197,(R Z6957 u70 70),Z2197,Z2197⟩,⟨Z2869,(R Z7790 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4746 u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1532,Z5970,Z1532,Z1532⟩,⟨(R u45 Z2331 45),(R Z7190 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z982,(R (R Z5242 u90 90) u112 112),Z982,Z982⟩,⟨(R u107 Z1830 107),Z6418,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2578 49),Z7479,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R Z5298 u112 112),Z1019,Z1019⟩,⟨Z1882,Z6516,Z1882,Z1882⟩,⟨Z2647,Z7519,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1158,(R (R Z5548 u96 96) u124 124),Z1158,Z1158⟩,⟨Z2056,(R Z6838 u64 64),Z2056,Z2056⟩,⟨Z2785,(R (R Z7666 u64 64) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z455,(R (R Z4452 u90 90) u112 112),Z455,Z455⟩,⟨(R Z1333 u28 28),(R Z5778 u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2234 107),(R (R Z6980 u70 70) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R Z7832 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z786 16),(R Z4862 u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1610 93),(R (R Z6056 u70 70) u88 88),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R Z2456 u64 64),(R Z7247 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1071,(R Z5373 u96 96),Z1071,Z1071⟩,⟨Z1939,Z6646,Z1939,Z1939⟩,⟨Z2677,Z7564,Z2677,Z2677⟩⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,⟨Z1190,(R (R Z5611 u90 90) u96 96),Z1190,Z1190⟩,⟨Z2075,(R (R Z6889 u70 70) u88 88),Z2075,Z2075⟩,⟨Z2827,Z7708,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4580 u96 96) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1412,(R Z5807 u112 112),Z1412,Z1412⟩,⟨(R u43 Z2252 43),(R Z7016 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4895 u112 112) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6186 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),Z7405,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1104,Z5414,Z1104,Z1104⟩,⟨(R Z1991 u70 70),(R Z6722 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2731,Z7601,Z2731,Z2731⟩⟩,⟨⟨Z352,(R Z4029 u112 112),Z352,Z352⟩,⟨Z1208,(R Z5648 u90 90),Z1208,Z1208⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6939 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z7772,Z2847,Z2847⟩⟩,⟨⟨Z606,Z4680,Z606,Z606⟩,⟨(R u93 Z1506 93),(R Z5855 u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2319 109),(R (R Z7036 u64 64) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z941,(R (R Z5048 u112 112) u124 124),Z941,Z941⟩,⟨Z1780,(R Z6348 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2550 113),Z7438,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3325⟩⟩,⟨⟨⟨Z180,Z3758,Z180,Z180⟩,⟨(R (R Z1142 u70 70) u88 88),Z5473,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2034,(R Z6794 u88 88),Z2034,Z2034⟩,⟨Z2769,(R Z7631 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z370 16),(R Z4236 u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1225,(R Z5757 u96 96),Z1225,Z1225⟩,⟨Z2203,(R Z6962 u70 70),Z2203,Z2203⟩,⟨Z2877,(R Z7795 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z732 16),(R Z4779 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1537,(R Z5984 u88 88),Z1537,Z1537⟩,⟨(R u45 Z2335 45),(R Z7201 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩,⟨⟨Z986,(R Z5268 u96 96),Z986,Z986⟩,⟨Z1849,Z6434,Z1849,Z1849⟩,⟨(R u49 Z2591 49),(R Z7487 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z993,(R Z5273 u96 96),Z993,Z993⟩,⟨Z1859,(R Z6458 u88 88),Z1859,Z1859⟩,⟨(R u113 Z2612 113),Z7499,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z186,Z3763,Z186,Z186⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5501 u112 112),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2044,Z6813,Z2044,Z2044⟩,⟨Z2774,(R Z7640 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4330 u96 96),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R (R Z5763 u96 96) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2213 43),(R Z6968 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2889 u88 88),Z7808,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4803 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1572,Z6022,Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z7221,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1030 92),(R Z5305 u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1887,Z6576,Z1887,Z1887⟩,⟨Z2653,(R Z7538 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u14 Z261 14),Z3828,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1163,(R Z5572 u112 112),Z1163,Z1163⟩,⟨Z2061,(R Z6855 u64 64),Z2061,Z2061⟩,⟨Z2797,(R Z7674 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u14 Z478 14),(R Z4560 u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1385 u28 28),(R (R Z5783 u96 96) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2240 107),(R Z6989 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2962,(R Z7841 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4867 u96 96),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1615,(R Z6072 u70 70),Z1615,Z1615⟩,⟨(R u49 Z2505 49),(R Z7271 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3205⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3632,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u93 Z1083 93),(R (R Z5379 u96 96) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,(R Z6686 u64 64),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7572 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨(R Z1195 u88 88),(R (R Z5620 u90 90) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2082,(R Z6904 u70 70),Z2082,Z2082⟩,⟨Z2833,(R Z7722 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z548 107),Z4592,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R u92 Z1464 92) u96 96) u124 124),(R Z5828 u112 112),(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124)⟩,⟨(R u45 Z2299 45),(R Z7022 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z894,(R Z4927 u96 96),Z894,Z894⟩,⟨Z1755,Z6298,Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z7414,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3260⟩⟩,⟨⟨⟨Z164,Z3694,Z164,Z164⟩,⟨Z1109,(R (R Z5440 u90 90) u124 124),Z1109,Z1109⟩,⟨Z1996,(R (R Z6730 u64 64) u70 70),Z1996,Z1996⟩,⟨Z2749,(R Z7611 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z357,(R Z4084 u96 96),Z357,Z357⟩,⟨Z1214,(R (R Z5669 u96 96) u124 124),Z1214,Z1214⟩,⟨Z2155,(R Z6944 u70 70),Z2155,Z2155⟩,⟨Z2859,(R Z7781 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u109 Z657 109),(R Z4704 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1514 93),(R (R Z5863 u112 112) u124 124),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2324 109),Z7141,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z967,(R Z5205 u124 124),Z967,Z967⟩,⟨(R u43 Z1792 43),Z6388,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),Z7457,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R Z5280 u112 112),Z1001,Z1001⟩,⟨Z1867,(R Z6478 u88 88),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z7506 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3773,Z190,Z190⟩,⟨Z1151,(R Z5527 u112 112),Z1151,Z1151⟩,⟨Z2049,(R Z6820 u88 88),Z2049,Z2049⟩,⟨Z2778,(R Z7653 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4382 u96 96),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1313,(R Z5770 u96 96),Z1313,Z1313⟩,⟨(R u107 Z2226 107),(R (R Z6973 u70 70) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2893,(R Z7816 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R Z4828 u90 90) u96 96),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1581,(R Z6042 u70 70),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7229 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3191⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R Z5317 u96 96),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z6588,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,Z7552,Z2664,Z2664⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1172,Z5576,Z1172,Z1172⟩,⟨Z2065,(R Z6868 u64 64),Z2065,Z2065⟩,⟨Z2817,(R Z7680 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4569 u96 96) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1390 92),Z5789,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2244 43),(R Z7004 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2993 u124 124),Z7846,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z795 16),Z4876,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1623 u96 96),(R Z6084 u70 70),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2509 113),(R Z7282 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1097,Z5393,Z1097,Z1097⟩,⟨Z1970,(R Z6700 u64 64),Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z341,Z3882,Z341,Z341⟩,⟨(R Z1199 u88 88),(R (R Z5638 u90 90) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2091,(R Z6911 u70 70),Z2091,Z2091⟩,⟨Z2837,(R Z7726 u64 64),Z2837,Z2837⟩⟩,⟨⟨(R u107 Z557 107),Z4616,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1495 93),Z5839,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2309 45),(R Z7027 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z922,(R Z4956 u96 96),Z922,Z922⟩,⟨Z1770,Z6316,Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R Z7423 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3292⟩⟩,⟨⟨⟨Z173,Z3713,Z173,Z173⟩,⟨Z1113,(R Z5466 u96 96),Z1113,Z1113⟩,⟨Z2020,Z6760,Z2020,Z2020⟩,⟨Z2757,Z7618,Z2757,Z2757⟩⟩,⟨⟨Z363,(R Z4213 u96 96),Z363,Z363⟩,⟨Z1218,Z5680,Z1218,Z1218⟩,⟨Z2178,(R Z6948 u70 70),Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R Z7786 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4732,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1518 93),Z5903,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2328 109),(R Z7162 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z972,Z5226,Z972,Z972⟩,⟨(R u107 Z1819 107),Z6406,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z7474,Z2575,Z2575⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1014 u28 28),(R Z5287 u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1879,(R (R Z6492 u64 64) u88 88),Z1879,Z1879⟩,⟨Z2640,(R (R Z7511 u64 64) u88 88),Z2640,Z2640⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1155,(R Z5545 u96 96),Z1155,Z1155⟩,⟨Z2053,(R Z6826 u88 88),Z2053,Z2053⟩,⟨Z2782,(R Z7657 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4430 u90 90) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,(R Z5775 u96 96),Z1317,Z1317⟩,⟨(R u107 Z2230 107),(R (R Z6977 u70 70) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),Z7828,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4859 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1591,(R Z6050 u70 70),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7237 u64 64) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R Z5335 u112 112),Z1065,Z1065⟩,⟨(R u109 Z1925 109),(R Z6600 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,Z7561,Z2673,Z2673⟩⟩,⟨⟨Z321,Z3861,Z321,Z321⟩,⟨Z1187,(R (R Z5588 u90 90) u96 96),Z1187,Z1187⟩,⟨Z2069,(R Z6880 u64 64),Z2069,Z2069⟩,⟨Z2821,(R Z7685 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4574 u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u92 Z1395 92),(R Z5797 u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2248 43),(R (R Z7008 u64 64) u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2997 u90 90),(R Z7851 u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4885,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6100 u64 64) u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z7289 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,(R Z5408 u112 112),Z1101,Z1101⟩,⟨Z1983,(R Z6713 u70 70),Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R Z7587 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z349,Z3886,Z349,Z349⟩,⟨Z1205,(R (R Z5645 u90 90) u112 112),Z1205,Z1205⟩,⟨(R Z2100 u112 112),(R (R Z6934 u70 70) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2841,(R Z7732 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u92 Z594 92),(R Z4654 u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1499 93),(R Z5845 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R Z7032 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R Z933 u90 90),(R Z5017 u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1775,Z6336,Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z7430 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨Z177,Z3719,Z177,Z177⟩,⟨Z1128,(R (R Z5470 u96 96) u124 124),Z1128,Z1128⟩,⟨Z2026,Z6788,Z2026,Z2026⟩,⟨Z2763,(R Z7626 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z367 16),(R Z4233 u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1222,(R Z5754 u96 96),Z1222,Z1222⟩,⟨Z2200,(R (R Z6958 u64 64) u70 70),Z2200,Z2200⟩,⟨Z2871,Z7791,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z688 14),Z4747,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u14 Z1533 14),Z5972,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u45 Z2332 45),Z7195,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z983,(R Z5248 u96 96),Z983,Z983⟩,⟨Z1833,Z6422,Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z7482 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3519,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1023 92),(R Z5300 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1883,Z6518,Z1883,Z1883⟩,⟨Z2648,(R Z7521 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1159,(R Z5549 u96 96),Z1159,Z1159⟩,⟨Z2057,Z6849,Z2057,Z2057⟩,⟨Z2786,(R Z7668 u88 88),Z2786,Z2786⟩⟩,⟨⟨Z459,(R Z4474 u96 96),Z459,Z459⟩,⟨Z1360,(R (R Z5779 u96 96) u112 112),Z1360,Z1360⟩,⟨(R u107 Z2235 107),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,Z7834,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4863 u96 96) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1611 93),(R Z6058 u70 70),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2490 49),Z7259,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R Z5374 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z6652 u64 64),Z1943,Z1943⟩,⟨(R Z2678 u124 124),(R Z7566 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z330,Z3868,Z330,Z330⟩,⟨Z1191,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1191,Z1191⟩,⟨Z2076,(R Z6890 u70 70),Z2076,Z2076⟩,⟨Z2828,(R Z7711 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u43 Z531 43),(R Z4582 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1447 92),(R (R Z5808 u112 112) u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2270 107),(R Z7017 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4896 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,Z6206,Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z7406,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3239⟩⟩,⟨⟨⟨Z139,Z3683,Z139,Z139⟩,⟨Z1105,(R (R Z5433 u90 90) u96 96),Z1105,Z1105⟩,⟨(R Z1992 u70 70),(R Z6725 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2734,Z7602,Z2734,Z2734⟩⟩,⟨⟨Z353,(R Z4030 u112 112),Z353,Z353⟩,⟨Z1209,(R Z5663 u96 96),Z1209,Z1209⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6940 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R Z7775 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u92 Z607 92),Z4692,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u93 Z1507 93),(R Z5856 u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2320 109),Z7102,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3105⟩,⟨⟨Z957,(R Z5198 u96 96),Z957,Z957⟩,⟨Z1781,Z6350,Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z7440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3328⟩⟩,⟨⟨⟨Z181,Z3759,Z181,Z181⟩,⟨(R Z1143 u88 88),Z5475,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,Z6801,Z2035,Z2035⟩,⟨Z2770,(R Z7632 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z371 16),(R Z4274 u96 96),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1226,(R (R Z5758 u96 96) u124 124),Z1226,Z1226⟩,⟨Z2204,(R Z6963 u70 70),Z2204,Z2204⟩,⟨Z2878,(R Z7796 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z750,Z4785,Z750,Z750⟩,⟨(R u14 Z1538 14),Z5994,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7211,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z988,(R Z5269 u96 96),Z988,Z988⟩,⟨Z1850,Z6438,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z7488 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (R Z5274 u96 96) u124 124),Z995,Z995⟩,⟨Z1861,(R Z6460 u88 88),Z1861,Z1861⟩,⟨(R u113 Z2613 113),(R Z7500 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z187,Z3765,Z187,Z187⟩,⟨Z1148,(R Z5515 u90 90),Z1148,Z1148⟩,⟨Z2046,Z6814,Z2046,Z2046⟩,⟨Z2775,(R Z7641 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4332 u96 96),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u93 Z1293 93),(R Z5764 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2214 43),(R Z6969 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2890 u88 88),(R Z7811 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4808 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1577,(R Z6026 u64 64),Z1577,Z1577⟩,⟨(R u109 Z2361 109),Z7223,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3186⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,(R Z5306 u112 112),Z1031,Z1031⟩,⟨Z1888,Z6582,Z1888,Z1888⟩,⟨Z2654,(R Z7545 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u14 Z262 14),Z3829,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1165,Z5573,Z1165,Z1165⟩,⟨Z2062,Z6859,Z2062,Z2062⟩,⟨Z2807,(R Z7675 u88 88),Z2807,Z2807⟩⟩,⟨⟨Z489,(R Z4562 u96 96),Z489,Z489⟩,⟨(R u92 Z1387 92),(R Z5785 u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2241 107),(R (R Z6991 u64 64) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2965,(R Z7842 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4868,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1616,(R Z6074 u70 70),Z1616,Z1616⟩,⟨(R u113 Z2506 113),Z7274,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,Z5384,Z1091,Z1091⟩,⟨Z1964,(R Z6688 u64 64),Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z7573 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z335,Z3878,Z335,Z335⟩,⟨(R Z1196 u88 88),(R Z5626 u90 90),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2085,(R (R Z6905 u70 70) u88 88),Z2085,Z2085⟩,⟨Z2834,Z7723,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z551 107),Z4596,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R u92 (R Z1465 u90 90) 92) u96 96) u124 124),(R (R Z5829 u112 112) u124 124),(R (R (R u92 (R Z1465 u90 90) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u90 90) 92) u96 96) u124 124)⟩,⟨(R u45 Z2300 45),(R Z7023 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z905,(R Z4932 u112 112),Z905,Z905⟩,⟨Z1756,(R Z6302 u88 88),Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z7418,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3261⟩⟩,⟨⟨⟨Z166,Z3707,Z166,Z166⟩,⟨Z1110,(R Z5444 u96 96),Z1110,Z1110⟩,⟨Z2006,(R Z6736 u88 88),Z2006,Z2006⟩,⟨Z2750,Z7613,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z358 16),(R Z4104 u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1215,(R Z5670 u96 96),Z1215,Z1215⟩,⟨Z2175,(R (R Z6945 u64 64) u70 70),Z2175,Z2175⟩,⟨(R Z2861 u64 64),Z7782,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4706 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1515 93),(R (R Z5866 u112 112) u124 124),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2325 109),(R Z7144 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z968,(R Z5212 u96 96),Z968,Z968⟩,⟨(R u43 Z1793 43),(R Z6400 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),(R Z7460 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z5281,Z1002,Z1002⟩,⟨Z1869,(R Z6480 u88 88),Z1869,Z1869⟩,⟨Z2626,(R Z7507 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z191,Z3774,Z191,Z191⟩,⟨Z1152,(R Z5542 u96 96),Z1152,Z1152⟩,⟨Z2050,(R Z6823 u88 88),Z2050,Z2050⟩,⟨Z2779,(R Z7654 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R Z4384 u96 96),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1314,(R (R Z5771 u96 96) u124 124),Z1314,Z1314⟩,⟨(R u107 Z2227 107),(R (R Z6974 u70 70) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),(R Z7817 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R Z4833 u90 90) u112 112),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1582,(R Z6044 u70 70),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7232 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1045,(R Z5322 u112 112),Z1045,Z1045⟩,⟨(R u45 Z1904 45),(R Z6597 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2666,(R Z7556 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1173,(R (R Z5578 u112 112) u124 124),Z1173,Z1173⟩,⟨Z2066,(R Z6873 u64 64),Z2066,Z2066⟩,⟨Z2818,(R (R Z7681 u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4570 u96 96) u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u92 Z1391 92),(R Z5791 u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2245 43),(R Z7005 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7847 u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4878 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1633 16),(R Z6086 u70 70),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2511 113),Z7283,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1098,Z5399,Z1098,Z1098⟩,⟨Z1972,(R Z6708 u64 64),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z7582,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨Z1202,(R Z5639 u90 90),Z1202,Z1202⟩,⟨Z2094,(R Z6913 u70 70),Z2094,Z2094⟩,⟨Z2838,Z7728,Z2838,Z2838⟩⟩,⟨⟨(R u107 Z558 107),Z4620,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1496 93),Z5842,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2311 45),(R Z7028 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z930 u90 90),(R Z5014 u96 96),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1771,Z6330,Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R Z7425 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨Z174,Z3715,Z174,Z174⟩,⟨Z1114,(R Z5467 u96 96),Z1114,Z1114⟩,⟨Z2021,(R Z6763 u64 64),Z2021,Z2021⟩,⟨Z2759,(R Z7622 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u16 Z364 16),(R Z4214 u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1219,(R (R Z5699 u112 112) u124 124),Z1219,Z1219⟩,⟨Z2180,(R Z6954 u70 70),Z2180,Z2180⟩,⟨Z2867,Z7787,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4734,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1519,(R Z5954 u70 70),Z1519,Z1519⟩,⟨Z2329,Z7170,Z2329,Z2329⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z979,(R Z5230 u112 112),Z979,Z979⟩,⟨(R u107 Z1827 107),Z6414,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z7477,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1017 92),Z5291,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1880,Z6506,Z1880,Z1880⟩,⟨Z2645,Z7517,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1156,(R (R Z5546 u96 96) u112 112),Z1156,Z1156⟩,⟨Z2054,(R (R Z6828 u64 64) u88 88),Z2054,Z2054⟩,⟨Z2783,(R Z7658 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4432 u90 90) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R (R Z5776 u96 96) u124 124),Z1327,Z1327⟩,⟨(R u107 Z2232 107),(R (R Z6978 u70 70) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R Z7829 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4860 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1592,(R Z6052 u70 70),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7242,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1067 u29 29),Z5336,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z1930 109),(R Z6626 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u124 124),Z7562,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z323,Z3862,Z323,Z323⟩,⟨Z1188,(R (R Z5608 u90 90) u96 96),Z1188,Z1188⟩,⟨Z2072,(R Z6882 u64 64),Z2072,Z2072⟩,⟨Z2822,(R (R Z7686 u64 64) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z512,(R Z4576 u96 96),Z512,Z512⟩,⟨Z1403,Z5798,Z1403,Z1403⟩,⟨(R u43 Z2250 43),(R Z7012 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7852 u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4889 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6118,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7292 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3674,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,(R (R Z5409 u112 112) u124 124),Z1102,Z1102⟩,⟨Z1986,(R Z6718 u70 70),Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z7598,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z350,(R Z4010 u96 96),Z350,Z350⟩,⟨Z1206,(R (R Z5646 u90 90) u112 112),Z1206,Z1206⟩,⟨(R Z2101 u112 112),(R Z6935 u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2844,Z7770,Z2844,Z2844⟩⟩,⟨⟨(R u92 Z599 92),(R Z4656 u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1500 93),(R Z5853 u112 112),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2316 109),(R (R Z7033 u64 64) u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z934 u90 90),Z5030,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1776,Z6338,Z1776,Z1776⟩,⟨(R u49 Z2532 49),(R Z7432 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨Z178,Z3722,Z178,Z178⟩,⟨Z1130,(R Z5471 u96 96),Z1130,Z1130⟩,⟨Z2028,Z6789,Z2028,Z2028⟩,⟨Z2764,Z7628,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z368 16),(R Z4234 u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1223,(R Z5755 u96 96),Z1223,Z1223⟩,⟨Z2201,(R (R Z6959 u70 70) u88 88),Z2201,Z2201⟩,⟨Z2872,Z7792,Z2872,Z2872⟩⟩,⟨⟨(R u14 Z696 14),Z4768,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u14 Z1535 14),Z5976,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7196,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z984,Z5252,Z984,Z984⟩,⟨Z1837,Z6426,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z7484,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1024 92),Z5301,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1884,(R Z6530 u64 64),Z1884,Z1884⟩,⟨Z2650,Z7531,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1160,(R Z5550 u96 96),Z1160,Z1160⟩,⟨Z2058,Z6850,Z2058,Z2058⟩,⟨Z2787,(R Z7669 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z460 14),(R Z4554 u96 96),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1371,(R (R (R Z5780 u96 96) u112 112) u124 124),Z1371,Z1371⟩,⟨(R u107 Z2237 107),(R Z6986 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2950,Z7835,Z2950,Z2950⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4864 u96 96),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1612 93),(R Z6066 u70 70),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u49 Z2491 49),Z7261,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z5376 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1955,(R Z6672 u64 64),Z1955,Z1955⟩,⟨(R Z2679 u124 124),(R Z7567 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨Z1192,(R (R (R Z5614 u90 90) u96 96) u124 124),Z1192,Z1192⟩,⟨Z2078,(R Z6892 u70 70),Z2078,Z2078⟩,⟨Z2830,Z7714,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z542 107),(R Z4584 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R Z5818 u112 112),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨(R u107 Z2272 107),(R Z7018 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4897 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,Z6218,Z1742,Z1742⟩,⟨(R u113 Z2519 113),Z7407,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3246⟩⟩,⟨⟨⟨Z141,Z3684,Z141,Z141⟩,⟨Z1106,(R Z5437 u90 90),Z1106,Z1106⟩,⟨(R Z1993 u70 70),(R Z6726 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2737,Z7603,Z2737,Z2737⟩⟩,⟨⟨Z354,(R Z4031 u112 112),Z354,Z354⟩,⟨Z1210,(R Z5665 u96 96),Z1210,Z1210⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6941 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,Z7776,Z2852,Z2852⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4698 u112 112) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u93 Z1509 93),(R Z5857 u124 124),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2321 109),(R Z7106 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z958,Z5199,Z958,Z958⟩,⟨Z1782,(R Z6356 u88 88),Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z7443 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3337⟩⟩,⟨⟨⟨Z182,Z3760,Z182,Z182⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5494 u112 112),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2038,(R Z6805 u64 64),Z2038,Z2038⟩,⟨Z2771,(R Z7637 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z372,(R Z4276 u96 96),Z372,Z372⟩,⟨Z1227,(R Z5760 u96 96),Z1227,Z1227⟩,⟨Z2205,(R Z6964 u70 70),Z2205,Z2205⟩,⟨Z2880,Z7799,Z2880,Z2880⟩⟩,⟨⟨Z764,(R Z4789 u96 96),Z764,Z764⟩,⟨(R u14 Z1539 14),Z5996,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 Z2337 45),(R Z7214 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z989,(R Z5270 u96 96),Z989,Z989⟩,⟨Z1853,Z6442,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z7489 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,(R Z5275 u96 96),Z996,Z996⟩,⟨Z1862,(R Z6466 u88 88),Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R Z7501 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z188,Z3767,Z188,Z188⟩,⟨Z1149,(R (R Z5516 u90 90) u112 112),Z1149,Z1149⟩,⟨Z2047,Z6815,Z2047,Z2047⟩,⟨Z2776,(R (R Z7642 u64 64) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4350 u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u93 Z1299 93),(R Z5768 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2222 43),(R (R Z6970 u64 64) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2891 u88 88),Z7813,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z776,(R Z4816 u96 96),Z776,Z776⟩,⟨Z1579,(R Z6028 u64 64),Z1579,Z1579⟩,⟨(R u109 Z2363 109),(R Z7226 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3188⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1035 92),(R Z5307 u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1889,Z6584,Z1889,Z1889⟩,⟨Z2660,Z7547,Z2660,Z2660⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨Z1167,(R Z5574 u124 124),Z1167,Z1167⟩,⟨Z2063,(R Z6862 u64 64),Z2063,Z2063⟩,⟨Z2815,(R (R Z7677 u64 64) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z500,(R Z4564 u96 96),Z500,Z500⟩,⟨(R u92 Z1388 92),(R (R Z5786 u96 96) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2242,(R Z7002 u70 70),Z2242,Z2242⟩,⟨Z2978,Z7844,Z2978,Z2978⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4869,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1617,(R Z6076 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2507 113),Z7278,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R Z5385 u112 112),Z1095,Z1095⟩,⟨Z1967,Z6694,Z1967,Z1967⟩,⟨(R u49 Z2694 49),(R Z7574 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z336,Z3880,Z336,Z336⟩,⟨(R Z1197 u88 88),(R (R Z5627 u90 90) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2087,(R Z6908 u70 70),Z2087,Z2087⟩,⟨Z2835,Z7724,Z2835,Z2835⟩⟩,⟨⟨(R u107 Z554 107),Z4600,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1493 93),(R Z5831 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R Z7024 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z906,Z4938,Z906,Z906⟩,⟨Z1768,(R Z6304 u88 88),Z1768,Z1768⟩,⟨(R u49 Z2525 49),Z7419,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3262⟩⟩,⟨⟨⟨Z167,Z3708,Z167,Z167⟩,⟨Z1111,(R Z5464 u96 96),Z1111,Z1111⟩,⟨Z2017,Z6739,Z2017,Z2017⟩,⟨Z2754,Z7614,Z2754,Z2754⟩⟩,⟨⟨Z359,Z4108,Z359,Z359⟩,⟨Z1216,(R Z5671 u96 96),Z1216,Z1216⟩,⟨Z2176,(R Z6946 u70 70),Z2176,Z2176⟩,⟨(R Z2864 u64 64),Z7783,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4708 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1516 93),(R (R Z5867 u112 112) u124 124),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2326 109),Z7147,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z969,(R Z5217 u112 112),Z969,Z969⟩,⟨(R u107 Z1815 107),(R Z6402 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R Z7467 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R Z5282 u124 124),Z1005,Z1005⟩,⟨Z1875,(R Z6486 u88 88),Z1875,Z1875⟩,⟨Z2628,(R Z7508 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1153,(R Z5543 u96 96),Z1153,Z1153⟩,⟨Z2051,(R Z6824 u88 88),Z2051,Z2051⟩,⟨Z2780,(R Z7655 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z414 1),(R Z4402 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R Z5773 u96 96),Z1315,Z1315⟩,⟨(R u107 Z2228 107),(R (R Z6975 u70 70) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),(R Z7822 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4834 u90 90),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1589,(R Z6046 u70 70),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7234 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1063 u29 29),(R Z5330 u96 96),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u109 Z1918 109),(R Z6598 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2667,Z7559,Z2667,Z2667⟩⟩,⟨⟨Z310,Z3859,Z310,Z310⟩,⟨Z1185,(R Z5579 u112 112),Z1185,Z1185⟩,⟨Z2067,Z6876,Z2067,Z2067⟩,⟨Z2819,(R Z7683 u88 88),Z2819,Z2819⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4571 u96 96) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u92 Z1393 92),Z5792,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2246 43),(R Z7006 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7848 u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z797 16),Z4879,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1639 16),(R Z6094 u70 70),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2512 113),(R Z7286 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1099,Z5402,Z1099,Z1099⟩,⟨Z1975,(R Z6710 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7583,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z344,Z3884,Z344,Z344⟩,⟨Z1203,(R (R Z5643 u90 90) u112 112),Z1203,Z1203⟩,⟨(R Z2096 u112 112),(R (R Z6916 u64 64) u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2839,(R Z7729 u64 64),Z2839,Z2839⟩⟩,⟨⟨Z565,Z4624,Z565,Z565⟩,⟨(R u93 Z1497 93),(R Z5843 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),(R Z7029 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z931 u90 90),(R Z5015 u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1772,Z6332,Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R Z7428 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨Z175,Z3716,Z175,Z175⟩,⟨Z1115,(R (R Z5468 u96 96) u112 112),Z1115,Z1115⟩,⟨Z2022,Z6779,Z2022,Z2022⟩,⟨Z2760,Z7623,Z2760,Z2760⟩⟩,⟨⟨Z365,(R Z4215 u96 96),Z365,Z365⟩,⟨Z1220,(R Z5701 u112 112),Z1220,Z1220⟩,⟨Z2195,(R Z6955 u70 70),Z2195,Z2195⟩,⟨Z2868,Z7788,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4741 u96 96),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u14 Z1531 14),(R Z5956 u70 70),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u45 Z2330 45),(R Z7172 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z980,(R (R Z5237 u90 90) u96 96),Z980,Z980⟩,⟨(R u107 Z1828 107),Z6416,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2577 49),(R Z7478 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R Z5293 u112 112),Z1018,Z1018⟩,⟨Z1881,Z6514,Z1881,Z1881⟩,⟨Z2646,Z7518,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1157,(R Z5547 u96 96),Z1157,Z1157⟩,⟨Z2055,Z6835,Z2055,Z2055⟩,⟨Z2784,(R (R Z7659 u64 64) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4450 u90 90) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1330 u28 28),(R Z5777 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2233 107),(R (R Z6979 u70 70) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R Z7831 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4861 u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1609 93),(R (R Z6054 u70 70) u88 88),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u16 Z2453 16),Z7244,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z5339,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1931 109),(R Z6628 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2676 u124 124),(R Z7563 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z328,Z3863,Z328,Z328⟩,⟨Z1189,(R (R Z5610 u90 90) u96 96),Z1189,Z1189⟩,⟨Z2074,(R Z6883 u64 64),Z2074,Z2074⟩,⟨Z2823,(R (R Z7687 u64 64) u88 88),Z2823,Z2823⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4578 u96 96) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1404,(R Z5802 u112 112),Z1404,Z1404⟩,⟨(R u43 Z2251 43),(R (R Z7015 u64 64) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2999⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4894 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6182,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7399 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1103,(R Z5412 u124 124),Z1103,Z1103⟩,⟨Z1990,(R (R Z6719 u70 70) u88 88),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7600,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z351,(R Z4012 u96 96),Z351,Z351⟩,⟨Z1207,(R (R Z5647 u90 90) u124 124),Z1207,Z1207⟩,⟨Z2102,(R Z6937 u70 70),Z2102,Z2102⟩,⟨Z2846,Z7771,Z2846,Z2846⟩⟩,⟨⟨(R u92 Z605 92),(R Z4676 u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u93 Z1501 93),(R (R Z5854 u112 112) u124 124),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2317 109),(R (R Z7035 u64 64) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z936,(R Z5042 u112 112),Z936,Z936⟩,⟨Z1778,(R Z6346 u64 64),Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3322⟩⟩,⟨⟨⟨Z179,Z3756,Z179,Z179⟩,⟨Z1139,(R Z5472 u96 96),Z1139,Z1139⟩,⟨Z2032,(R Z6792 u64 64),Z2032,Z2032⟩,⟨Z2768,(R Z7629 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z369,(R Z4235 u112 112),Z369,Z369⟩,⟨Z1224,(R (R Z5756 u96 96) u112 112),Z1224,Z1224⟩,⟨Z2202,(R Z6960 u70 70),Z2202,Z2202⟩,⟨Z2874,(R Z7793 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z724,(R Z4774 u96 96),Z724,Z724⟩,⟨(R u14 Z1536 14),Z5978,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u45 Z2334 45),Z7198,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z985,(R Z5253 u112 112),Z985,Z985⟩,⟨Z1847,Z6430,Z1847,Z1847⟩,⟨(R u49 Z2590 49),(R Z7485 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z5303 u112 112),Z1025,Z1025⟩,⟨Z1885,(R Z6532 u64 64),Z1885,Z1885⟩,⟨Z2651,Z7534,Z2651,Z2651⟩⟩,⟨⟨(R Z244 u70 70),Z3817,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1161,Z5558,Z1161,Z1161⟩,⟨Z2059,Z6851,Z2059,Z2059⟩,⟨Z2795,(R (R Z7672 u64 64) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u14 Z471 14),(R Z4556 u96 96),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1383 u28 28),(R (R Z5781 u96 96) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2238 107),(R Z6987 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,(R Z7836 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4865 u96 96) u124 124),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1613 93),(R Z6068 u70 70),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u49 Z2495 49),(R Z7264 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1078,(R (R Z5377 u96 96) u112 112),Z1078,Z1078⟩,⟨Z1956,Z6682,Z1956,Z1956⟩,⟨(R Z2680 u124 124),(R Z7569 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,⟨Z1193,(R (R Z5615 u90 90) u96 96),Z1193,Z1193⟩,⟨Z2079,(R (R Z6900 u64 64) u70 70),Z2079,Z2079⟩,⟨Z2831,Z7718,Z2831,Z2831⟩⟩,⟨⟨(R u107 Z545 107),(R Z4586 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R u92 (R Z1461 u90 90) 92) u96 96) u124 124),Z5819,(R (R (R u92 (R Z1461 u90 90) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u90 90) 92) u96 96) u124 124)⟩,⟨(R u107 Z2277 107),(R Z7020 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4898 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1743,(R Z6232 u64 64),Z1743,Z1743⟩,⟨(R u113 Z2521 113),(R Z7410 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3255⟩⟩,⟨⟨⟨Z160,Z3686,Z160,Z160⟩,⟨Z1107,(R (R Z5438 u90 90) u112 112),Z1107,Z1107⟩,⟨(R Z1994 u70 70),(R Z6727 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2746,(R Z7604 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u16 Z355 16),(R Z4032 u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1212,(R Z5666 u96 96),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6942 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z7777,Z2853,Z2853⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4700 u112 112) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1510 93),Z5858,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2322 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z959,(R Z5203 u112 112),Z959,Z959⟩,⟨Z1784,Z6384,Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z7455,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3351⟩⟩,⟨⟨⟨Z184,Z3761,Z184,Z184⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5496 u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2041,(R Z6806 u88 88),Z2041,Z2041⟩,⟨Z2772,(R Z7638 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z373 16),Z4300,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1254,(R Z5761 u96 96),Z1254,Z1254⟩,⟨Z2206,(R Z6966 u70 70),Z2206,Z2206⟩,⟨Z2883,(R Z7802 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z772 u80 80),(R Z4794 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1554 93),Z6010,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7215 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z990,(R Z5271 u96 96),Z990,Z990⟩,⟨Z1856,(R Z6446 u64 64),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z7490,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27236 ok27236)
