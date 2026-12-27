import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872496543862660726840) (lf 1153029269363392572) (lf 57349)) (node (lf 31338833174565) (lf 107214866972730) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115557171377) (lf 1409148) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843421) (lf 6936723444023752441864) (lf 1843421) (lf 1843421))) (node (node (lf 110511187370119) (lf 3293453) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511141) (lf 1080966174814896186) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 14228062292) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 882806686598234124) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 3547567) (lf 12013707411) (lf 12013707411)) (node (lf 133602945163411) (lf 819738703387082776) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 927847084676726848) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630988) (lf 6494001601647080685604) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1810581) (lf 3252619) (lf 1810581) (lf 1810581)) (node (lf 105015911276715) (lf 7600923336363444011038) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 1062965521945559082) (lf 1827033) (lf 1827033)) (node (lf 141303419363505) (lf 1153035865225297962) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1204363) (lf 14020088513050675347516) (lf 1153035866567475262) (lf 1204363)) (node (lf 57728186064937) (lf 10604380190) (lf 57728186064937) (lf 57728186064937)) (node (lf 1613893) (lf 1008919577772163150) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 1153022668803866632) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885787659) (lf 3359007) (lf 2885787659) (lf 2885787659)) (node (lf 16040468647) (lf 927853683088670796) (lf 16040468647) (lf 16040468647)) (node (lf 13893214411) (lf 837769594571014198) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 140751447654412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 3293521) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 8855392002071987912728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353743) (lf 1144024264971616328) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080994217999302828) (lf 9002803831672416895012) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1581209) (lf 3441023) (lf 1581209) (lf 1581209)) (node (lf 173731159212093) (lf 1080950780041494558) (lf 173731159212093) (lf 173731159212093)) (node (lf 5973385289) (lf 936849883133509688) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464106941382832) (lf 7231979457584931782704) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10000343173) (lf 9445881518900173848766) (lf 1153052360450097232) (lf 10000343173)) (node (lf 101716168319113) (lf 927833891879370792) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172896167502018) (lf 112162668904506) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 1153035862943596552) (lf 1876163) (lf 1876163))) (node (node (lf 43432789794823) (lf 3309863) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071953479747289230) (lf 6715326495137909162008) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344237589254090412032012) (lf 1144014369366933558) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404841) (lf 8560081961807954444302) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 31337759285257) (lf 3490145) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 8264898036627138740254) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 1144046255204171888) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 8781713118765142343716) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1351717) (lf 10940039198) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 819747499211669544) (lf 69823216672799) (lf 69823216672799)) (node (lf 761931) (lf 140753059340392) (lf 761931) (lf 761931)) (node (lf 68727597867109) (lf 1153052358302613552) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 1342130965958639626) (lf 13691387980) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1646665) (lf 139650862661696) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 747687700647411724) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015049) (lf 3359031) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174817457) (lf 94568201519128) (lf 16174817457) (lf 16174817457)) (node (lf 61028331806735) (lf 9371900854828492554298) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 8781695092272004923406) (lf 7449960491) (lf 7449960491))) (node (node (lf 7969822186296669536392) (lf 3309933) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565532897432) (lf 10604216350) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002018649834406084) (lf 950352990869733412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 8560145025396877279270) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10847144912192706764834) (lf 16107044931) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140200551833759) (lf 9371873823335123632168) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826971) (lf 6493893499862860808200) (lf 1826971) (lf 1826971)) (node (lf 8121147447) (lf 8707800052675719594040) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 286727) (lf 8389615731) (lf 1153035866433257532) (lf 286727)) (node (lf 26940786663433) (lf 711652313672171544) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728433) (lf 864793394579767354) (lf 141300197728433) (lf 141300197728433)) (node (lf 794719) (lf 7674611221371986198536) (lf 794719) (lf 794719))) (node (node (lf 110512261111941) (lf 3244303) (lf 110512261111941) (lf 110512261111941)) (node (lf 846773498580123812) (lf 918839886764146752) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128106595131529) (lf 15033368672) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 882808885621522444) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3293509) (lf 1220629) (lf 1220629)) (node (lf 1089971177395601554) (lf 9371783742546483036184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418185) (lf 1008911877969543232) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 7231871364596804927524) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10551960965571011592206) (lf 3506553) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001260109995) (lf 864777998195752990) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 950357389721616432) (lf 1728711) (lf 1728711)) (node (lf 132507057856689) (lf 1153055656434892842) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 7158066364012550996100) (lf 2089087) (lf 1153035866970128452) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 900806796556959774) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412128261) (lf 139649520484476) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 8707709954294892953608) (lf 843877) (lf 843877))) (node (node (lf 10403045515) (lf 3490079) (lf 10403045515) (lf 10403045515)) (node (lf 12819194023) (lf 1008919575893114958) (lf 12819194023) (lf 12819194023)) (node (lf 13893197963) (lf 7822284278442500816950) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642341) (lf 140753461166092) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2080563219) (lf 3424599) (lf 2080563219) (lf 2080563219)) (node (lf 101717107957927) (lf 8855446045267516456984) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 1144026463994871884) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856897103) (lf 8560136017098110894116) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1843393) (lf 86871082557470) (lf 1843393) (lf 1843393)) (node (lf 12953559213) (lf 11544100904) (lf 12953559213) (lf 12953559213)) (node (lf 8120967257) (lf 1062965522885083192) (lf 8120967257) (lf 8120967257)) (node (lf 8255348851) (lf 8560172052492199690288) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 13221666949) (lf 141304291786976) (lf 1153052362060709992) (lf 13221666949)) (node (lf 128105521225897) (lf 92368641392680) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670172895966150788) (lf 131953878499386) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 8781713103371979554824) (lf 1892515) (lf 1892515))) (node (node (lf 9731956875) (lf 3244331) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446953) (lf 711652312061558808) (lf 62126769446953) (lf 62126769446953)) (node (lf 130305886871749) (lf 8855301948771138011194) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 7674647253467540111374) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10330573028832560988168) (lf 3195235) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279136297) (lf 11544018974) (lf 66524279136297) (lf 66524279136297)) (node (lf 1745107) (lf 950373879711924232) (lf 1745107) (lf 1745107)) (node (lf 16175194319) (lf 6936768496512700645414) (lf 16175194319) (lf 16175194319))) (node (node (lf 10773348921001831055364) (lf 1409091) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140200686117051) (lf 7379562412976084877352) (lf 140200686117051) (lf 140200686117051)) (node (lf 679963) (lf 140753462091886) (lf 679963) (lf 679963)) (node (lf 13724936101522781798484) (lf 1153024870645727282) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 16107307120) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 139651399532616) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 1044925280483049484) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559503) (lf 3359035) (lf 114910844559503) (lf 114910844559503)) (node (lf 132503030833297) (lf 102264782405656) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929432590) (lf 1080966173472718906) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 1153052356020912142) (lf 15906726091) (lf 15906726091))) (node (node (lf 3959676955) (lf 3285391) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 8264961087021922041886) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 1044957720103157796) (lf 729159) (lf 729159)) (node (lf 62129454063665) (lf 1153051258119880742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282306727) (lf 1335420) (lf 12282306727) (lf 12282306727)) (node (lf 35738356260921) (lf 92367299215400) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056395) (lf 7674512142180183867400) (lf 2056395) (lf 2056395)) (node (lf 8523800631) (lf 1153049060304551992) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816755) (lf 8781713131959281877052) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 864774701003046936) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559289) (lf 1080973873275338824) (lf 17248559289) (lf 17248559289)) (node (lf 1843423) (lf 7231916385199915925512) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3195157) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763674276) (lf 105562780958784) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7969930299079227113608) (lf 16107143280) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 1071960072789655564) (lf 16577798375) (lf 16577798375))) (node (node (lf 1243039678052057092) (lf 3457353) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638441930803) (lf 9371810764144247308312) (lf 34638441930803) (lf 34638441930803)) (node (lf 12396716473473078771784) (lf 105561438748736) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057823917) (lf 6567833613938326896676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12819095695) (lf 3375485) (lf 12819095695) (lf 12819095695)) (node (lf 9224227824150619963546) (lf 9371864810638310735902) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023647) (lf 1062965522348212272) (lf 2023647) (lf 2023647)) (node (lf 141303419314385) (lf 8781478938181588418608) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 2483101701) (lf 14093884496544365527102) (lf 1153051260133146692) (lf 2483101701)) (node (lf 97318121824393) (lf 86871083253790) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115943859833552900) (lf 116560447045686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 8560145008904202862600) (lf 942183) (lf 942183))) (node (node (lf 147335430619140) (lf 3227941) (lf 147335430619140) (lf 147335430619140)) (node (lf 16040583339) (lf 123154966970464) (lf 16040583339) (lf 16040583339)) (node (lf 59928551710789) (lf 900819989354315830) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 6125057700878335901710) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282175639) (lf 3440987) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091735) (lf 1080947481775046680) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085524113) (lf 1144027563506499662) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503521126143666995278) (lf 7674728330355460833316) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 303139) (lf 1179683) (lf 303139) (lf 303139)) (node (lf 35738356244511) (lf 102265856147496) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901657) (lf 1062972120223285308) (lf 8120901657) (lf 8120901657)) (node (lf 16443662515) (lf 8707800048277673082928) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1006706695) (lf 1157564758318907584) (lf 1153055660998295662) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 109962706681928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217785703672605851654) (lf 109964048269376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 738668406630367244) (lf 1990819) (lf 1990819))) (node (node (lf 13892722831) (lf 3211569) (lf 13892722831) (lf 13892722831)) (node (lf 167133284139057) (lf 7084306412609045069848) (lf 167133284139057) (lf 167133284139057)) (node (lf 8707854109071898132676) (lf 900822188377571386) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 8560145012202737745934) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12416393367) (lf 3178857) (lf 12416393367) (lf 12416393367)) (node (lf 66524816023577) (lf 105563719991326) (lf 66524816023577) (lf 66524816023577)) (node (lf 1744981) (lf 116009885581324) (lf 1744981) (lf 1744981)) (node (lf 17114718415) (lf 1153018272770555942) (lf 17114718415) (lf 17114718415))) (node (node (lf 774711505958748292) (lf 12214362166) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819325111) (lf 7822320299542938452008) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608356753915930) (lf 792708304429219848) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443654356) (lf 7010609525898806263864) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 9740061028098481635332) (lf 3211529) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550758539) (lf 918834389206007862) (lf 12550758539) (lf 12550758539)) (node (lf 57729796874249) (lf 131955086458956) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 855775192826560524) (lf 15638241445) (lf 15638241445))) (node (node (lf 14027202705) (lf 3277117) (lf 14027202705) (lf 14027202705)) (node (lf 8855301943827363070096) (lf 123155503644696) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8191291231262545068174) (lf 900825486912454720) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 1153018271562596372) (lf 16040943787) (lf 16040943787))) (node (node (lf 1532059) (lf 3457393) (lf 1532059) (lf 1532059)) (node (lf 33539064487979) (lf 7084387480700872769566) (lf 33539064487979) (lf 33539064487979)) (node (lf 974931) (lf 950356289807319082) (lf 974931) (lf 974931)) (node (lf 132507192107241) (lf 8707664936990316838954) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 127004935774343) (lf 100066497888310) (lf 127004935774343) (lf 127004935774343)) (node (lf 11806208975238779568176) (lf 12483657786) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321749) (lf 6936714436824497684488) (lf 6510321749) (lf 6510321749)) (node (lf 17114783975) (lf 1153055657374416952) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1335429) (lf 16846250171) (lf 1153055657642852412) (lf 1335429)) (node (lf 31338833158153) (lf 1080947483117223960) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 927853684967718988) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1153018270757289992) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399556) (lf 3375385) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879669903) (lf 954873081829687368) (lf 11879669903) (lf 11879669903)) (node (lf 8560262142083443753096) (lf 17046683772) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 1071964470836232204) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268876933) (lf 3359055) (lf 10268876933) (lf 10268876933)) (node (lf 30239992635415) (lf 7822347312344609701912) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912858316945) (lf 8855355999663247949896) (lf 114912858316945) (lf 114912858316945)) (node (lf 1080994218402152620) (lf 7231916400593078714404) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1581215) (lf 3539325) (lf 1581215) (lf 1581215)) (node (lf 68723839311931) (lf 9371873817837565493278) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023575) (lf 1062965522482430002) (lf 2023575) (lf 2023575)) (node (lf 9445818464107210014928) (lf 8560136023695180660784) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 4630618117) (lf 141304358985919) (lf 8781695128555888640080) (lf 4630618117)) (node (lf 128104447402121) (lf 837761899331797032) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377215173) (lf 12214829110) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 8560226073697495678984) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1207006482449645572) (lf 3162407) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040386703) (lf 139647641436280) (lf 16040386703) (lf 16040386703)) (node (lf 59928820162573) (lf 954863184882860086) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751456828358694338600) (lf 8781388847497343172622) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282224791) (lf 3375457) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 6862945487022662680606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855378520966094717072) (lf 1144037459111116896) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735787) (lf 8707800041680603316260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1351843) (lf 10939990040) (lf 1351843) (lf 1351843)) (node (lf 69823350956063) (lf 11275272232) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 140752455172156) (lf 15101272265) (lf 15101272265)) (node (lf 9224480056519836713138) (lf 8781695110963702595632) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617434119) (lf 3195139) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 12214992950) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 123158187999296) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 1071934784021839884) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892706439) (lf 3162419) (lf 13892706439) (lf 13892706439)) (node (lf 16174686381) (lf 756688308335345688) (lf 16174686381) (lf 16174686381)) (node (lf 1062970472097464516) (lf 8855364999165921312826) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449976939) (lf 8560226076996030562318) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094446217) (lf 3342697) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719529) (lf 116558836432926) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632852) (lf 936826793389326350) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 7231970444888118886438) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1026915284114751620) (lf 13087801408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325179) (lf 918826691014000680) (lf 17114325179) (lf 17114325179)) (node (lf 2056413) (lf 1071931485486940168) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 7674728341350577111096) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9740205152083657170950) (lf 3178765) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304007577771) (lf 1144014370574942262) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485861384) (lf 13825409102) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 1044931877552914444) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812111379) (lf 3408193) (lf 1812111379) (lf 1812111379)) (node (lf 11289920813158002606098) (lf 139648178307096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1712209) (lf 9371864829330008408128) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 8781587009179482718228) (lf 1941613) (lf 1941613))) (node (node (lf 12550627467) (lf 3195253) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 8855274911780210950174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 581655) (lf 950363986388828202) (lf 581655) (lf 581655)) (node (lf 141303419363561) (lf 1153024870108856362) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 127005875298439) (lf 927843783054745658) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187618913452080) (lf 14228488276) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8389369941) (lf 8781388844198808289288) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 1153025970828460092) (lf 66528306077753) (lf 66528306077753)))))) (node (node (node (node (node (lf 90117) (lf 13872496542763149099064) (lf 8560226102284798001212) (lf 90117)) (node (lf 22542605918217) (lf 105564056027200) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559225) (lf 17047060606) (lf 12953559225) (lf 12953559225)) (node (lf 14832804045) (lf 7674593206973476683784) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261111943) (lf 3326221) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 102264246042682) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 14228095060) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 936849882931986444) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 3178821) (lf 12013723795) (lf 12013723795)) (node (lf 133603213598867) (lf 7084387477402337886232) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434569) (lf 9371873836529263165504) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429788193594314408036) (lf 6789149506826970382372) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1810621) (lf 3375481) (lf 1810621) (lf 1810621)) (node (lf 105015911211163) (lf 7822284265248361283614) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777863) (lf 1071972721200316458) (lf 1777863) (lf 1777863)) (node (lf 132507191877809) (lf 1153049059365027882) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335435) (lf 14020088513050675216444) (lf 1153049060707205182) (lf 1335435)) (node (lf 57727649128457) (lf 819742003264143390) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412161093) (lf 1144030865128407124) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 7010609499510527197192) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5033271307) (lf 3408159) (lf 5033271307) (lf 5033271307)) (node (lf 12819243151) (lf 1008918476381487180) (lf 12819243151) (lf 12819243151)) (node (lf 15772262603) (lf 9371783759039157452854) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 140753058463756) (lf 1908841) (lf 1908841))) (node (node (lf 2080579607) (lf 3391829) (lf 2080579607) (lf 2080579607)) (node (lf 93696104703966975552176150) (lf 954846691940007960) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178595473) (lf 8855365009061525962828) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 1153018272636338212) (lf 1957999) (lf 1957999))) (node (node (lf 1843353) (lf 3473791) (lf 1843353) (lf 1843353)) (node (lf 106115557187757) (lf 1080950780309930014) (lf 106115557187757) (lf 106115557187757)) (node (lf 8120901717) (lf 950373882933149752) (lf 8120901717) (lf 8120901717)) (node (lf 9445818463007429755056) (lf 8560145030894435418160) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 11074084997) (lf 9408965512754617893054) (lf 1153055658985029712) (lf 11074084997)) (node (lf 128105521160357) (lf 954855489643642920) (lf 128105521160357) (lf 128105521160357)) (node (lf 7822338331541218279556) (lf 113262180548666) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 8707908112678497615880) (lf 1925351) (lf 1925351))) (node (node (lf 1215988393071165446) (lf 3326247) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1071961176731369614) (lf 7084261376612771282968) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344827939109294114947084) (lf 7527136375461634375738) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 8707655914397899292686) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 756691606870229022) (lf 35737953558569) (lf 35737953558569)) (node (lf 696403) (lf 116009886015530) (lf 696403) (lf 696403)) (node (lf 16175194343) (lf 1153051257985663012) (lf 16175194343) (lf 16175194343))) (node (node (lf 1315073083908046852) (lf 10603749406) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 11732696719070832541726) (lf 7084387486198430908456) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1007709) (lf 140753059438696) (lf 1007709) (lf 1007709)) (node (lf 68727597867093) (lf 1153055656837546032) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 13825605710) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259987013) (lf 123158724870216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 792723697592205324) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059465) (lf 3424567) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686353) (lf 94568201551896) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644900102929465414) (lf 1008908579166224442) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255266859) (lf 1153049057485979662) (lf 8255266859) (lf 8255266859))) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (node (lf 101717040758936) (lf 139648580960286) (lf 101717040758936) (lf 101717040758936)) (node (lf 8117540287063797563540) (lf 950356289404665892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 1153025969352065062) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10847144904496058220550) (lf 1335416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17114325151) (lf 954855488033030184) (lf 17114325151) (lf 17114325151)) (node (lf 1728715) (lf 7674485120582419595272) (lf 1728715) (lf 1728715)) (node (lf 8523800691) (lf 8781587028970692018232) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 548871) (lf 8389615723) (lf 8707908141265799938108) (lf 548871)) (node (lf 57727649128487) (lf 756688309945958424) (lf 57727649128487) (lf 57727649128487)) (node (lf 17248559293) (lf 918844286689706056) (lf 17248559293) (lf 17248559293)) (node (lf 778319) (lf 6789194527430081380360) (lf 778319) (lf 778319))) (node (node (lf 110512261177481) (lf 3293455) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709976289488486564) (lf 1008911879311720512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668971721) (lf 15033401440) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798631) (lf 936852081955274764) (lf 7986798631) (lf 7986798631))) (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (node (lf 1089973376418857106) (lf 7527136356769936703512) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62128917192781) (lf 1080969471739166784) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 7674593222366639472676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10551960982613777399830) (lf 3539321) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7010609527555859234970) (lf 9371810767442782191646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023635) (lf 1004403883784994864) (lf 2023635) (lf 2023635)) (node (lf 141303419347153) (lf 7674674293757002055728) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1089541) (lf 69827243663423) (lf 8707908145663846449220) (lf 1089541)) (node (lf 92919941079177) (lf 918821195066474526) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926090784102505085681668) (lf 102266795671606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876645) (lf 8781496930589865377800) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3522847) (lf 11476787339) (lf 11476787339)) (node (lf 11476983951) (lf 1080977169931173966) (lf 11476983951) (lf 11476983951)) (node (lf 15772246155) (lf 864791192066850870) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642313) (lf 140753863868428) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3691241495) (lf 3490135) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957911) (lf 1008889887468552216) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556881) (lf 1008919574282502222) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574799) (lf 8707709969688055742500) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12953264273) (lf 89620802043934) (lf 12953264273) (lf 12953264273)) (node (lf 105565801365676) (lf 864785697729937448) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510288921) (lf 140751649833016) (lf 6510288921) (lf 6510288921)) (node (lf 7852679219) (lf 8707746005082144538672) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221798021) (lf 141304291786944) (lf 1153055660595642472) (lf 13221798021)) (node (lf 128104984289417) (lf 92368641425448) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 12483231802) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1153051256106614792) (lf 1990891) (lf 1990891))) (node (node (lf 9731956871) (lf 3309867) (lf 9731956871) (lf 9731956871)) (node (lf 167130062790696) (lf 9371657641756916432920) (lf 167130062790696) (lf 167130062790696)) (node (lf 130306155323589) (lf 864793391090106426) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461640) (lf 8560136005003482988558) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10330573028832560971784) (lf 3228003) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524279136281) (lf 900814494077878302) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728707) (lf 936823495659749384) (lf 1728707) (lf 1728707)) (node (lf 17114718443) (lf 7010555472807673069606) (lf 17114718443) (lf 17114718443))) (node (node (lf 1315106069256880132) (lf 112161730093132) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12953575607) (lf 8265006128515753967656) (lf 12953575607) (lf 12953575607)) (node (lf 1007691) (lf 140753864646772) (lf 1007691) (lf 1007691)) (node (lf 13724936103172250566740) (lf 8707718984583891894322) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 1179768) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 113263388508236) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 1071946878649925644) (lf 15906709733) (lf 15906709733))) (node (node (lf 11879456905) (lf 3391803) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 105563317338136) (lf 106114751733905) (lf 106114751733905)) (node (lf 100949364644899552838074382) (lf 9372026955618059157562) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 6493992585651732906004) (lf 15906726059) (lf 15906726059))) (node (node (lf 1302683) (lf 3342703) (lf 1302683) (lf 1302683)) (node (lf 34638710399027) (lf 819742001653530654) (lf 34638710399027) (lf 34638710399027)) (node (lf 974937) (lf 950352991003951142) (lf 974937) (lf 974937)) (node (lf 13577312605488510992464) (lf 1153052357631524902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11342766215) (lf 1015875) (lf 11342766215) (lf 11342766215)) (node (lf 35738356260913) (lf 1144006672785539112) (lf 35738356260913) (lf 35738356260913)) (node (lf 1663131) (lf 6125057697579801018376) (lf 1663131) (lf 1663131)) (node (lf 7986798647) (lf 8781713129760258621496) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1106053) (lf 17114816747) (lf 9003074060844199149628) (lf 1106053)) (node (lf 31339370061861) (lf 918817896531591192) (lf 31339370061861) (lf 31339370061861)) (node (lf 17248559281) (lf 109962706485320) (lf 17248559281) (lf 17248559281)) (node (lf 1827023) (lf 7674638242969750470664) (lf 1827023) (lf 1827023))) (node (node (lf 7379454313395251101828) (lf 3227925) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877965025444) (lf 1144019868133081152) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8560226109437932765320) (lf 139654083887216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 140750105313292) (lf 15638257863) (lf 15638257863))) (node (node (lf 1243039678253408260) (lf 3490121) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 31339772796967) (lf 900803496679899160) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396716473473078755400) (lf 1144019866925105216) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057627309) (lf 6789194542823244169252) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 8191210140077751713934) (lf 3391869) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224218816401005428890) (lf 8265069173412979130398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826967) (lf 140751649767472) (lf 1826967) (lf 1826967)) (node (lf 141303419314353) (lf 1153022671488221232) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4630585349) (lf 14093884494345342271550) (lf 1153052359644790852) (lf 4630585349)) (node (lf 128104984289447) (lf 86871083286558) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747322053) (lf 123157516910646) (lf 117111747322053) (lf 117111747322053)) (node (lf 843843) (lf 8781505937789120135176) (lf 843843) (lf 843843))) (node (node (lf 1207006482449645572) (lf 3260709) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040419471) (lf 123154967003232) (lf 16040419471) (lf 16040419471)) (node (lf 42336231399437) (lf 8265060179407863906358) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487820872) (lf 6493992582353198022670) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10671546515) (lf 3490139) (lf 10671546515) (lf 10671546515)) (node (lf 135802505339063) (lf 9372026936926361485336) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178546321) (lf 1008922872817385556) (lf 132505178546321) (lf 132505178546321)) (node (lf 13503584177088541573198) (lf 8781532974780047196196) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 319523) (lf 1335440) (lf 319523) (lf 319523)) (node (lf 69823350956091) (lf 105564391079976) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272277) (lf 140750105501756) (lf 15101272277) (lf 15101272277)) (node (lf 16846348531) (lf 8781587024572645507120) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 2617319431) (lf 141303352131776) (lf 2617319431) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 112161729937484) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893181639) (lf 112163071557696) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 747675606019325964) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480971) (lf 3244337) (lf 10671480971) (lf 10671480971)) (node (lf 11879686313) (lf 7379454317788934766616) (lf 11879686313) (lf 11879686313)) (node (lf 990906280989769924) (lf 9371846811632964010042) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080992019110232232) (lf 7674728318260832927758) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 101715094462601) (lf 3211625) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279021593) (lf 109961766567966) (lf 66524279021593) (lf 66524279021593)) (node (lf 64327135043605) (lf 122607358050316) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 6936804525309719674918) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1026915284316102818) (lf 12483584058) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105015911309471) (lf 8855337967672552390696) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827037) (lf 846751500762972168) (lf 1827037) (lf 1827037)) (node (lf 134706416615636) (lf 8707709980683172020280) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 9740205143286557491204) (lf 3227913) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772115115) (lf 954863186225037366) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877828) (lf 13691191372) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 792726996127137804) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489248256136) (lf 3277119) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 131951596797976) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 8855355995265201438784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 1153022669609173012) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671579283) (lf 3482023) (lf 10671579283) (lf 10671579283)) (node (lf 34638576115755) (lf 7527109338470707314718) (lf 34638576115755) (lf 34638576115755)) (node (lf 679959) (lf 950357389318963242) (lf 679959) (lf 679959)) (node (lf 141303419363565) (lf 1153019372550635562) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282290311) (lf 107214598537270) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047702584) (lf 12886310976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 7231862342004387381256) (lf 6510321741) (lf 6510321741)) (node (lf 17114783927) (lf 7231979464182001549372) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1138823) (lf 1144052310303654074) (lf 7674728344649111994430) (lf 1138823)) (node (lf 57728185999397) (lf 83572548370456) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 1008918478260535372) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 7674647250169005228040) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3424537) (lf 1138699) (lf 1138699)) (node (lf 16040468651) (lf 1008916277358231624) (lf 16040468651) (lf 16040468651)) (node (lf 1663051) (lf 7084387493895012302902) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 140750642249740) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295441557) (lf 3440975) (lf 14295441557) (lf 14295441557)) (node (lf 65424633258023) (lf 8265069170114444247064) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709085573321) (lf 918844283200045128) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855504637150434525356) (lf 7674638258362913259556) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1843359) (lf 3359103) (lf 1843359) (lf 1843359)) (node (lf 173727132655674) (lf 9371900839435329765406) (lf 173727132655674) (lf 173727132655674)) (node (lf 9076798002143725928598) (lf 140751649783858) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107210014896) (lf 8707709976285125509168) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2483200005) (lf 9445881521099734106334) (lf 1153049061915164752) (lf 2483200005)) (node (lf 101716705222821) (lf 864783497096069160) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111478853765) (lf 139650191573046) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 8707800026287440527368) (lf 1892581) (lf 1892581))) (node (node (lf 147339658502148) (lf 3211559) (lf 147339658502148) (lf 147339658502148)) (node (lf 16040583311) (lf 139647641436284) (lf 16040583311) (lf 16040583311)) (node (lf 51132458639373) (lf 1008906380142968886) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751488355205487591464) (lf 7674593210272011567118) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12282159239) (lf 3408225) (lf 12282159239) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 7084306415907579953182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906966672) (lf 1144037459111149664) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 8781587017975575740452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1368227) (lf 13087473688) (lf 1368227) (lf 1368227)) (node (lf 34638576148511) (lf 11275305000) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 140751649882174) (lf 14564270233) (lf 14564270233)) (node (lf 2007157) (lf 1153049059767681072) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 58827831861259) (lf 12483428410) (lf 58827831861259) (lf 58827831861259)) (node (lf 13893165191) (lf 131954281152576) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 738671705165299724) (lf 7047258181) (lf 7047258181))) (node (node (lf 13892837519) (lf 3195187) (lf 13892837519) (lf 13892837519)) (node (lf 12953460905) (lf 756688308603781144) (lf 12953460905) (lf 12953460905)) (node (lf 1062970472298815684) (lf 9371873833230728282170) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7315742795) (lf 8781587005880947834894) (lf 7315742795) (lf 7315742795))) (node (node (lf 119309428007061) (lf 3178861) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288604825) (lf 123155906297886) (lf 106115288604825) (lf 106115288604825)) (node (lf 134704738771141) (lf 936826794194632718) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946225) (lf 8560136018197622521894) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1368103) (lf 13691805772) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 8265069178910537269288) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810587) (lf 140746615259144) (lf 1810587) (lf 1810587)) (node (lf 8121147507) (lf 8707746009480191049784) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 9740205152083657170948) (lf 3195149) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915460059301) (lf 864793392700719162) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614661) (lf 13825441870) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 1062946276330831884) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422724115) (lf 3440961) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 7084369463003828371480) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523156041) (lf 8265069192104676802624) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792478797) (lf 1153035863748902932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1269909) (lf 3228021) (lf 1269909) (lf 1269909)) (node (lf 105016045559987) (lf 837756400163045406) (lf 105016045559987) (lf 105016045559987)) (node (lf 974871) (lf 950367284923760682) (lf 974871) (lf 974871)) (node (lf 132507192074449) (lf 8707718980185845383210) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8486322021408760414342) (lf 954865381221548067) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691389105) (lf 15033794656) (lf 106115691389105) (lf 106115691389105)) (node (lf 8389369933) (lf 1153011673687425032) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466164312) (lf 7674728343549600366652) (lf 13872496543863466164312) (lf 13872496543863466164312)))))) (node (node (node (node (node (lf 90119) (lf 2056315) (lf 8707800054874742849596) (lf 90119)) (node (lf 57727112241189) (lf 918844280247222307) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728441) (lf 900819992575541302) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810645) (lf 8560036922513145774088) (lf 1810645) (lf 1810645))) (node (node (lf 92918464454789) (lf 3162383) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812916909) (lf 1144016569598197818) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906181) (lf 139652204838996) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 1062950674377408524) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013756563) (lf 3195205) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 8264979098121896673304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192783) (lf 954868682440998976) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749317144652) (lf 6936723459416915230756) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 120958896783508) (lf 3424633) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001528610987) (lf 8265006123018195828766) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023641) (lf 1098994318964588586) (lf 2023641) (lf 2023641)) (node (lf 141303419347177) (lf 1153051258388316202) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1597579) (lf 14020088513050138345532) (lf 1153052359242137662) (lf 1597579)) (node (lf 57728185999369) (lf 837756401773658142) (lf 57728185999369) (lf 57728185999369)) (node (lf 55530505183301) (lf 1080987067414872160) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821457) (lf 7674692286165279014920) (lf 17248821457) (lf 17248821457))) (node (node (lf 2885804043) (lf 3440927) (lf 2885804043) (lf 2885804043)) (node (lf 16040583345) (lf 1080976070419546188) (lf 16040583345) (lf 16040583345)) (node (lf 13758980235) (lf 7379562420672666271798) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 1071986461069115404) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1677910023) (lf 3473749) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407757334) (lf 954846692208443416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 954875279242330188) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574827) (lf 8560118002699601379364) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1581201) (lf 3506559) (lf 1581201) (lf 1581201)) (node (lf 12953559227) (lf 9372026940224896368670) (lf 12953559227) (lf 12953559227)) (node (lf 5973385241) (lf 1044951124375568440) (lf 5973385241) (lf 5973385241)) (node (lf 1990771) (lf 1153025970023153712) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221568645) (lf 141304358904033) (lf 8781713156148537688168) (lf 13221568645)) (node (lf 128104447385737) (lf 1008898685172187176) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 116560715481146) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 8781695088973470040072) (lf 1990887) (lf 1990887))) (node (node (lf 1216014781350232070) (lf 3162411) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1071961176731336846) (lf 8264852997332330070040) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912724082885) (lf 7600923351756606799930) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388457) (lf 9002803819577788989454) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10330573011789929414664) (lf 3539297) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 756691607138664478) (lf 35737953558553) (lf 35737953558553)) (node (lf 942163) (lf 950352988990685192) (lf 942163) (lf 942163)) (node (lf 140203907735759) (lf 1153014974235623462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1315106069458231330) (lf 13087522846) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115691405495) (lf 837761897721184296) (lf 106115691405495) (lf 106115691405495)) (node (lf 761883) (lf 1099008065611399276) (lf 761883) (lf 761883)) (node (lf 66528306045013) (lf 6936804531906789441586) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 14228258900) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729796874311) (lf 13422755912) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 882795691481792524) (lf 7852564549) (lf 7852564549))) (node (node (lf 11879456911) (lf 3506487) (lf 11879456911) (lf 11879456911)) (node (lf 97318390276241) (lf 1144008873553674264) (lf 97318390276241) (lf 97318390276241)) (node (lf 100948774286038799349235726) (lf 1008908579434659898) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 8781713106670514438158) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080595987) (lf 3162479) (lf 2080595987) (lf 2080595987)) (node (lf 864792845495894168) (lf 6863008537417445982238) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002018649834406036) (lf 1004399484933111844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 8560226090190170095654) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88859811120682653817520134) (lf 1597560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9371810785588751548574) (lf 1008898683561574440) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056403) (lf 8781289765007005958152) (lf 2056403) (lf 2056403)) (node (lf 7986896951) (lf 1153035866164822072) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 155659) (lf 8389615675) (lf 8781695117560772362300) (lf 155659)) (node (lf 31338833174537) (lf 10201727000) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953526449) (lf 927851485944463432) (lf 12953526449) (lf 12953526449)) (node (lf 1040479) (lf 6936768480020026228744) (lf 1040479) (lf 1040479))) (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693907620) (lf 1080969473349779520) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035209) (lf 139653010145376) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 1044938474622779404) (lf 6912794663) (lf 6912794663))) (node (node (lf 46730922074117) (lf 3162439) (lf 46730922074117) (lf 46730922074117)) (node (lf 8929061901273685835922) (lf 8265006119719660945432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192777) (lf 1080969472007602240) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307900154029) (lf 8560036937906308562980) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551960982613777399822) (lf 3187075) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150620029098) (lf 7527172388865490616350) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728663) (lf 950362887279837232) (lf 1728663) (lf 1728663)) (node (lf 141303419347121) (lf 8560118009296671146032) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 872488965) (lf 14093884496544902529118) (lf 9003056050843736145988) (lf 872488965)) (node (lf 128104447402149) (lf 927828394321231902) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 105565330604086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1153024867827154952) (lf 942181) (lf 942181))) (node (node (lf 13624500363) (lf 3178789) (lf 13624500363) (lf 13624500363)) (node (lf 16040419495) (lf 1144030863249358932) (lf 16040419495) (lf 16040419495)) (node (lf 8634004080183119200394) (lf 864791192335286326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 6493920524759159963662) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10268893331) (lf 3359067) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669491) (lf 1008889887736987672) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579089) (lf 1008919574550937678) (lf 132505178579089) (lf 132505178579089)) (node (lf 110621361578709332567834702) (lf 1153024869706203172) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 15101075609) (lf 86871082819614) (lf 15101075609) (lf 15101075609)) (node (lf 1564735) (lf 94569275260968) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 140752455139384) (lf 8120901705) (lf 8120901705)) (node (lf 16577896691) (lf 1153029268558086192) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 882795696851320965) (lf 141304291655872) (lf 1153052362329145452) (lf 882795696851320965)) (node (lf 128105521160329) (lf 1144006673993547816) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302198343) (lf 12483264570) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 1153052355618258952) (lf 1925315) (lf 1925315))) (node (node (lf 113809185431687) (lf 3326251) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369155863667154984) (lf 92369177608216) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 130306960662733) (lf 864793391358541882) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080992019110461608) (lf 8707709957593427836942) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10268893333) (lf 3309923) (lf 10268893333) (lf 10268893333)) (node (lf 35737953443865) (lf 100066161770526) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990867) (lf 1004417075240370184) (lf 1990867) (lf 1990867)) (node (lf 16040943823) (lf 7674638259462424887334) (lf 16040943823) (lf 16040943823))) (node (node (lf 95119098552453) (lf 12214255651) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200686117047) (lf 864783495485456424) (lf 140200686117047) (lf 140200686117047)) (node (lf 614427) (lf 639585914816921608) (lf 614427) (lf 614427)) (node (lf 134706416615636) (lf 1153025970157371442) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 1179772) (lf 102815948431499) (lf 102815948431499)) (node (lf 57730333745221) (lf 116561923440716) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 792724797103849484) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026940553) (lf 3178813) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607913) (lf 109961363914776) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405666967695) (lf 102262903865402) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 7231862348601457147924) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269907) (lf 3375473) (lf 1269907) (lf 1269907)) (node (lf 34638710399019) (lf 819742001921966110) (lf 34638710399019) (lf 34638710399019)) (node (lf 729111) (lf 1004399485067329574) (lf 729111) (lf 729111)) (node (lf 13577312605488510795824) (lf 8560081977201117233194) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15503532199) (lf 17046986878) (lf 15503532199) (lf 15503532199)) (node (lf 35738356228145) (lf 1144006672785571880) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056347) (lf 6493992579054663139336) (lf 2056347) (lf 2056347)) (node (lf 17114783987) (lf 1153051259327840312) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1138821) (lf 17114816699) (lf 1153051259596275772) (lf 1138821)) (node (lf 26940786647049) (lf 954846693550620696) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545776) (lf 109962706518088) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2089183) (lf 8560081958509419560968) (lf 2089183) (lf 2089183))) (node (node (lf 7379454317793297612932) (lf 3277077) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879669927) (lf 918844284810657864) (lf 11879669927) (lf 11879669927)) (node (lf 8560262138234951729288) (lf 1015928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 936853181466918924) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268876947) (lf 3391821) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 8265060162915189489688) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 7600977402648716738632) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307497500845) (lf 6936768495413189017636) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302681) (lf 3416479) (lf 1302681) (lf 1302681)) (node (lf 9224227823600260169882) (lf 8855364983772758523934) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023623) (lf 140752455073840) (lf 2023623) (lf 2023623)) (node (lf 132506789224625) (lf 7231970450385677025328) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1409392645) (lf 141304358985975) (lf 1153055658179723332) (lf 1409392645)) (node (lf 101716168335497) (lf 1144001176435408926) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907840344261) (lf 131953610063926) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 7674728314962298044424) (lf 942187) (lf 942187))) (node (node (lf 1207006482449645572) (lf 3309861) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12819161231) (lf 1144037460319125600) (lf 12819161231) (lf 12819161231)) (node (lf 59928820162629) (lf 918834387863830582) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820840) (lf 7231862345302922264590) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12282159251) (lf 3539291) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1143997876692549656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906966728) (lf 1144030862041382996) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503584177088541540430) (lf 1153029267752779812) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 352291) (lf 1179715) (lf 352291) (lf 352291)) (node (lf 35738356211743) (lf 116559507521576) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 140751649865788) (lf 14564368585) (lf 14564368585)) (node (lf 16577880243) (lf 1153035865627951152) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764803079) (lf 3162371) (lf 4764803079) (lf 4764803079)) (node (lf 8560118009301034123400) (lf 113261241565262) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503794375) (lf 113262583201856) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 792711602964119564) (lf 1876069) (lf 1876069))) (node (node (lf 13892706443) (lf 3309873) (lf 13892706443) (lf 13892706443)) (node (lf 12953460909) (lf 7527028270378879615000) (lf 12953460909) (lf 12953460909)) (node (lf 1062963875027697860) (lf 8265060181606887161914) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080992018976014504) (lf 8781532962685419290638) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10268876937) (lf 3228009) (lf 10268876937) (lf 10268876937)) (node (lf 11511056563710617518104) (lf 112160789856286) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 102762974726248130400632900) (lf 17181696012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 8560118003799113007142) (lf 1974385) (lf 1974385))) (node (node (lf 8412490009117514285188) (lf 13087752250) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 900812292504485928) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810643) (lf 882780298318807048) (lf 1810643) (lf 1810643)) (node (lf 134706416615636) (lf 1153024871048380472) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 9740205152082650513412) (lf 3293449) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633913990596238000266) (lf 1008906381753581622) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 13691224140) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 882802288551657484) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 11289668611578869858322) (lf 10201530392) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125265038) (lf 918839885153534016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 8707709960891962720276) (lf 15772246187) (lf 15772246187))) (node (node (lf 12550660251) (lf 3506545) (lf 12550660251) (lf 12550660251)) (node (lf 34638576050203) (lf 7600896314765679738910) (lf 34638576050203) (lf 34638576050203)) (node (lf 778263) (lf 950360687853895722) (lf 778263) (lf 778263)) (node (lf 132507192107217) (lf 1153022671085568042) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15503646887) (lf 918836583665713187) (lf 15503646887) (lf 15503646887)) (node (lf 1441187619047702576) (lf 13423181896) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389402717) (lf 7674584199774221926408) (lf 8389402717) (lf 8389402717)) (node (lf 16577781943) (lf 8560145037491505184828) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204359) (lf 68727329366077) (lf 8560172060188781084734) (lf 1204359)) (node (lf 57727112224777) (lf 1143997877900525592) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 1080976072298594380) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 7674674271766769500168) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3490073) (lf 1006739467) (lf 1006739467)) (node (lf 12819243175) (lf 1080973871396290632) (lf 12819243175) (lf 12819243175)) (node (lf 5302231115) (lf 7379535399074901999670) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 1044949469739221004) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295408773) (lf 3457359) (lf 14295408773) (lf 14295408773)) (node (lf 93694038668630720082395158) (lf 927825094444171288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178595529) (lf 8855365006862502707272) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080994218401956012) (lf 8560081973902582349860) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 15100797081) (lf 3383707) (lf 15100797081) (lf 15100797081)) (node (lf 1423205656265465914) (lf 1008893186003435550) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1777753) (lf 950362887816708152) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 8781496952580097933360) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630683653) (lf 9445881521099733975230) (lf 8781713142954398154832) (lf 4630683653)) (node (lf 97318121808009) (lf 900812294115098664) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 105565599039546) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 8781587002582412951560) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3227943) (lf 1171471) (lf 1171471)) (node (lf 855780697633505422) (lf 6198817661073102192664) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 59928551661581) (lf 1008906380411404342) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205353373736) (lf 7231916388498450808846) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 6715326495144419672198) (lf 3440993) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 7379454321087469649950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609906933904) (lf 131949717815408) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194347) (lf 1153035864822644772) (lf 16175194347) (lf 16175194347))) (node (node (lf 1400995) (lf 89620399226904) (lf 1400995) (lf 1400995)) (node (lf 69823216705591) (lf 139649252048936) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627771322520) (lf 140752455336016) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 68727597867123) (lf 8781713125362212110384) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 9597689991) (lf 3227907) (lf 9597689991) (lf 9597689991)) (node (lf 1342104577679573002) (lf 12886081600) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15503777927) (lf 12885884992) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 792714901499052044) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600770206283894702214) (lf 3227955) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879653521) (lf 11543969816) (lf 11879653521) (lf 11879653521)) (node (lf 1695823) (lf 954865383637680186) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 9002947934765865107470) (lf 7315742763) (lf 7315742763))) (node (node (lf 12416393353) (lf 3195245) (lf 12416393353) (lf 12416393353)) (node (lf 864792845495894168) (lf 131951999451166) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311307415701) (lf 950352989795991572) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 8707709970787567370278) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 56628540137479) (lf 15033172003) (lf 56628540137479) (lf 56628540137479)) (node (lf 12819292319) (lf 927833890268758056) (lf 12819292319) (lf 12819292319)) (node (lf 1827019) (lf 6051171642093026263048) (lf 1827019) (lf 1827019)) (node (lf 8523817079) (lf 1153029269094957112) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 92918464454791) (lf 3244301) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739125925) (lf 918836588229263418) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 139651802185806) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 1071953475719790604) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3506497) (lf 10134659219) (lf 10134659219)) (node (lf 102816619585683) (lf 8264961083723387158552) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 8855365002464456196160) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 1153051256911921172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1548443) (lf 3277173) (lf 1548443) (lf 1548443)) (node (lf 105016045559979) (lf 837756400431480862) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038938879508502) (lf 950373881993625642) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074417) (lf 1153025969620500522) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1384489) (lf 954865381221621818) (lf 1384489) (lf 1384489)) (node (lf 141300197744825) (lf 16107536496) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466164280) (lf 8707746011679214305340) (lf 13872496543863466164280) (lf 13872496543863466164280)))))) (node (node (node (node (node (lf 155655) (lf 8523849851) (lf 8781587031169715273788) (lf 155655)) (node (lf 31339370061863) (lf 139648916504700) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953559217) (lf 100067101835318) (lf 12953559217) (lf 12953559217)) (node (lf 1810637) (lf 1153012773199069192) (lf 1810637) (lf 1810637))) (node (node (lf 110510650499205) (lf 3211535) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 900825488254632000) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 131956428636256) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 140749836845068) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376620322978) (lf 837753101896597528) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750395977) (lf 1008911877701107776) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429788191944845590604) (lf 7010510435711887654948) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 8855301933377975222302) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 140751649718314) (lf 1777815) (lf 1777815)) (node (lf 132507057856721) (lf 1153052357899960362) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597587) (lf 14020088509751603462204) (lf 8781587035567761784900) (lf 1597587)) (node (lf 97318121824421) (lf 864777999537930270) (lf 97318121824421) (lf 97318121824421)) (node (lf 55531042086981) (lf 131952939040880) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191888) (lf 8560136001704948105224) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5033517067) (lf 3473695) (lf 5033517067) (lf 5033517067)) (node (lf 16040468623) (lf 1144026465202847820) (lf 16040468623) (lf 16040468623)) (node (lf 15772278987) (lf 7600923349557583544374) (lf 15772278987) (lf 15772278987)) (node (lf 66527500755017) (lf 140753326931980) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3691192343) (lf 3359063) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091763) (lf 9371900836136794882072) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579145) (lf 9372026965513663807564) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856929871) (lf 1153022670682914852) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1843345) (lf 3539327) (lf 1843345) (lf 1843345)) (node (lf 12685107373) (lf 1144001175227432990) (lf 12685107373) (lf 12685107373)) (node (lf 6510288969) (lf 1044957721445335096) (lf 6510288969) (lf 6510288969)) (node (lf 7986913395) (lf 7674728336952530599984) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 141304358904001) (lf 1153051262549065832) (lf 11074183301)) (node (lf 101716705222793) (lf 1080956279210246184) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 123157785346106) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 1153049057083326472) (lf 1892547) (lf 1892547))) (node (node (lf 1216014782356905994) (lf 3195179) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 1450033) (lf 8855148807692109463576) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 7822284280641524072506) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108474212521) (lf 1153018271159943182) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330573028832560988180) (lf 3162467) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023607) (lf 9371702681051725103134) (lf 66524816023607) (lf 66524816023607)) (node (lf 679955) (lf 936823494854443016) (lf 679955) (lf 679955)) (node (lf 17114734831) (lf 6789194543922755797030) (lf 17114734831) (lf 17114734831))) (node (node (lf 10773348921001831055364) (lf 1409187) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575611) (lf 9371783751342576058408) (lf 12953575611) (lf 12953575611)) (node (lf 680011) (lf 140753327775852) (lf 680011) (lf 680011)) (node (lf 13724918087124272316500) (lf 8707709977384637136946) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 12550774955) (lf 15033565280) (lf 12550774955) (lf 12550774955)) (node (lf 57729259986953) (lf 13422788680) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 936838887815544844) (lf 7852564517) (lf 7852564517))) (node (node (lf 14026940559) (lf 3178809) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833321) (lf 100065759117336) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929465358) (lf 1080966173204283450) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1153051256509267982) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080595979) (lf 3211631) (lf 2080595979) (lf 2080595979)) (node (lf 105565532782744) (lf 7084369466302363254814) (lf 105565532782744) (lf 105565532782744)) (node (lf 9003002017000365523092) (lf 1004403882979688484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722499121) (lf 1153035864956862502) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10847144912192639614982) (lf 1015843) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581121) (lf 1008898683830009896) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1152999579059339272) (lf 1728667) (lf 1728667)) (node (lf 8523800679) (lf 8707908139066776682552) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 548875) (lf 8523833403) (lf 1153049060572987452) (lf 548875)) (node (lf 57728185999399) (lf 819738704729260056) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197695665) (lf 1008916279237279816) (lf 141300197695665) (lf 141300197695665)) (node (lf 778271) (lf 7010555456314998652936) (lf 778271) (lf 778271))) (node (node (lf 6198790635083801870468) (lf 3178773) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877965025450) (lf 105562780926016) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8560262142083443769540) (lf 16107110512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 1062952873400696844) (lf 16040927463) (lf 16040927463))) (node (node (lf 1243006692703223812) (lf 3424585) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1499191) (lf 864774699660869656) (lf 1499191) (lf 1499191)) (node (lf 12396716465226540220488) (lf 9372026958916594040896) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057823949) (lf 1153012775078117412) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10551960982613777367054) (lf 3219847) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150620029082) (lf 9371846796239801221150) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827015) (lf 1044957720908464176) (lf 1827015) (lf 1827015)) (node (lf 132507057660081) (lf 8707691961886615994416) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1409359877) (lf 14093884496544902398014) (lf 1153049061109858372) (lf 1409359877)) (node (lf 101716705222823) (lf 1008893187614048286) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115941660810297348) (lf 109963377180726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 7674701293364533772296) (lf 876647) (lf 876647))) (node (node (lf 909820593553129611) (lf 3195173) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12819193999) (lf 1080987065535823968) (lf 12819193999) (lf 12819193999)) (node (lf 1679437) (lf 9371810780636921724982) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 7674512145478718750734) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268893319) (lf 3391835) (lf 10268893319) (lf 10268893319)) (node (lf 105015777091751) (lf 9371954879332323426328) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353737) (lf 9371954909019137376334) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503584177088541573222) (lf 8560145024297365651492) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1008911880251703440) (lf 107212988088350) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 35738356244535) (lf 100066832859176) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 1062965523153518652) (lf 5973286937) (lf 5973286937)) (node (lf 16846332147) (lf 8560226095687728234544) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1105927) (lf 1157564758318907584) (lf 1153055660864077932) (lf 1105927)) (node (lf 6789194545579406164104) (lf 1409168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6912860231) (lf 139650460008506) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 1153055654153191432) (lf 1990851) (lf 1990851))) (node (node (lf 10671497359) (lf 3178801) (lf 10671497359) (lf 10671497359)) (node (lf 167133284016168) (lf 6715371531134182948888) (lf 167133284016168) (lf 167133284016168)) (node (lf 130306960629957) (lf 9371810782835944980538) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 1153024868229808142) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268893321) (lf 3342691) (lf 10268893321) (lf 10268893321)) (node (lf 66524816023593) (lf 102265185058846) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728659) (lf 140752454746120) (lf 1728659) (lf 1728659)) (node (lf 17114718439) (lf 8560081975002093977638) (lf 17114718439) (lf 17114718439))) (node (node (lf 125905692598437) (lf 12215148598) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 1007643) (lf 738665108095467528) (lf 1007643) (lf 1007643)) (node (lf 16443654372) (lf 1153035865762168882) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 17046831230) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259970569) (lf 123158993305676) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 846767993437601804) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559497) (lf 3244349) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030800529) (lf 116558433779736) (lf 132503030800529) (lf 132503030800529)) (node (lf 8781650092566125297862) (lf 1144016568390221882) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 1153014973027663892) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269899) (lf 3441009) (lf 1269899) (lf 1269899)) (node (lf 34638710399003) (lf 9371765731446508404766) (lf 34638710399003) (lf 34638710399003)) (node (lf 680007) (lf 1044957720237375526) (lf 680007) (lf 680007)) (node (lf 13577312604388730732592) (lf 1153018273038991402) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 100616656707719) (lf 17047249022) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222010417) (lf 12215222326) (lf 35738222010417) (lf 35738222010417)) (node (lf 9224371956932425629850) (lf 6789140484234552836104) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577880247) (lf 1153052358839484472) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204357) (lf 16846315707) (lf 1153052359107919932) (lf 1204357)) (node (lf 57727649128485) (lf 1008889889079164952) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 1144024268058640456) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 8781442887394336833544) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399558) (lf 3293461) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243179) (lf 927851484065415240) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443769480) (lf 17046683768) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 1044939574134423564) (lf 16577847527) (lf 16577847527))) (node (node (lf 14295408787) (lf 3457357) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680295) (lf 918817895189413912) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595533) (lf 7822338331533634011208) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080994218402152652) (lf 7010555471708161441828) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (node (lf 1548349) (lf 927828392979054622) (lf 1548349) (lf 1548349)) (node (lf 1630359) (lf 950360688390766642) (lf 1630359) (lf 1630359)) (node (lf 141303419117745) (lf 7674692308155511570480) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2483134469) (lf 141304358985967) (lf 8707908152260916215888) (lf 2483134469)) (node (lf 128105521160359) (lf 11275468840) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713432342661) (lf 12214796342) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 1153029265873731592) (lf 876611) (lf 876611))) (node (node (lf 147339658502154) (lf 3326245) (lf 147339658502154) (lf 147339658502154)) (node (lf 16040583335) (lf 131951060025456) (lf 16040583335) (lf 16040583335)) (node (lf 44535388872717) (lf 927841587118587958) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 7674584203072756809742) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671546503) (lf 3318163) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925158) (lf 92369580261406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265082710607389065360) (lf 123153624793184) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13503584176538450182222) (lf 8560226089090658467876) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 417827) (lf 1597584) (lf 417827) (lf 417827)) (node (lf 69823350956087) (lf 123156577386536) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368537) (lf 140750105600060) (lf 14564368537) (lf 14564368537)) (node (lf 16846315699) (lf 8707908134668730171440) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 8560118009301034107016) (lf 131952939237488) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13490512007) (lf 116561118134336) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 936826793187459084) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480967) (lf 3326257) (lf 10671480967) (lf 10671480967)) (node (lf 11879686289) (lf 7822176175558769311768) (lf 11879686289) (lf 11879686289)) (node (lf 1062970472298815690) (lf 9371864826031473524794) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1925227) (lf 1153029266276384782) (lf 1925227) (lf 1925227))) (node (node (lf 12416393365) (lf 3309929) (lf 12416393365) (lf 12416393365)) (node (lf 11511308769138242404392) (lf 113260301500446) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 102762089264516544363790356) (lf 950352989393338382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 1153022670817132582) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1026913085091496068) (lf 12886237248) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12819325087) (lf 9371846801737359360040) (lf 12819325087) (lf 12819325087)) (node (lf 1810635) (lf 936823494652559368) (lf 1810635) (lf 1810635)) (node (lf 16443539668) (lf 1153025970560024632) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 79791760605869319544422404) (lf 3326217) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 100065222787126) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877768) (lf 123159127523406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 936845484885409804) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 3375425) (lf 1543675923) (lf 1543675923)) (node (lf 11289920815357227327522) (lf 10201563160) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092016033906830) (lf 918839885421969472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 1153024868632461332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12550627475) (lf 3178869) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 7822257243650597011486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974919) (lf 950362886877184042) (lf 974919) (lf 974919)) (node (lf 132507192107185) (lf 8707709972986590625834) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15503515783) (lf 918836583665786938) (lf 15503515783) (lf 15503515783)) (node (lf 1441187619047669808) (lf 13691617356) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820749) (lf 8560027915313891016712) (lf 6241820749) (lf 6241820749)) (node (lf 1144050111280365750) (lf 8707718990081450033212) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1597575) (lf 14020088513050675347548) (lf 8707800055974254477374) (lf 1597575)) (node (lf 31339370061833) (lf 756691608480841758) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663171) (lf 112161729740876) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 8560117987306438590472) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1812045835) (lf 3522841) (lf 1812045835) (lf 1812045835)) (node (lf 11879637135) (lf 1144024266179592264) (lf 11879637135) (lf 11879637135)) (node (lf 7181262859) (lf 7822257256844736544822) (lf 7181262859) (lf 7181262859)) (node (lf 15503777959) (lf 1071971067906097164) (lf 15503777959) (lf 15503777959))) (node (node (lf 954846693886673028) (lf 3211601) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855654) (lf 8265096191712208519192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858284177) (lf 927851482723237960) (lf 114912858284177) (lf 114912858284177)) (node (lf 1067481769849749676) (lf 8781442902787499622436) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 173731159187514) (lf 1008893186271871006) (lf 173731159187514) (lf 173731159187514)) (node (lf 6510288981) (lf 1004407182856798264) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107209818288) (lf 1153024870511509552) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4630814725) (lf 9445881521099197104318) (lf 1153051260938453072) (lf 4630814725)) (node (lf 128104984289445) (lf 918826692624613416) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747289221) (lf 109963645616186) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 9002947931467330224136) (lf 1990885) (lf 1990885))) (node (node (lf 43432789794827) (lf 3260711) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176731369638) (lf 86871619387416) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344827939109294114947140) (lf 1080963974449463350) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 7674638246268285353998) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1253401) (lf 3473761) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 7527028273677414498334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609772716176) (lf 1144046255204139120) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203907735783) (lf 1153049058962374692) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1466531) (lf 10603487262) (lf 1466531) (lf 1466531)) (node (lf 69823216705567) (lf 7084369471799921393704) (lf 69823216705567) (lf 69823216705567)) (node (lf 761939) (lf 1062977069569114216) (lf 761939) (lf 761939)) (node (lf 66528306159701) (lf 1153051258790969392) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965346338) (lf 13422952520) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8486430125394151096454) (lf 12885917760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 882786895388639244) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731956873) (lf 3309875) (lf 9731956873) (lf 9731956873)) (node (lf 16174686377) (lf 819749700382408728) (lf 16174686377) (lf 16174686377)) (node (lf 44535523106831) (lf 954865383906115642) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449960523) (lf 1153035863346249742) (lf 7449960523) (lf 7449960523))) (node (node (lf 14564139161) (lf 3244397) (lf 14564139161) (lf 14564139161)) (node (lf 105565532897448) (lf 10604183582) (lf 105565532897448) (lf 105565532897448)) (node (lf 134704470204565) (lf 1004393987374891044) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 1153024869840420902) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10846928731713944436742) (lf 15033720928) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114325175) (lf 927833890537193512) (lf 17114325175) (lf 17114325175)) (node (lf 2056415) (lf 6124958618387998687240) (lf 2056415) (lf 2056415)) (node (lf 8121147495) (lf 8560226100085774745656) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 110510650499207) (lf 3260685) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884139) (lf 1008908580776837178) (lf 130304812884139) (lf 130304812884139)) (node (lf 110514274869385) (lf 123159530176596) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 140749299908620) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3522881) (lf 10403094675) (lf 10403094675)) (node (lf 133603213631667) (lf 819738703118647320) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 927847084408291392) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792429645) (lf 1153052356423565332) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1548437) (lf 3309941) (lf 1548437) (lf 1548437)) (node (lf 103916399648939) (lf 9371783745845017919518) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777875) (lf 1044951123436044330) (lf 1777875) (lf 1777875)) (node (lf 141303419363537) (lf 1153029268155433002) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 26940786663461) (lf 102265521143866) (lf 26940786663461) (lf 26940786663461)) (node (lf 17248559295) (lf 1409144) (lf 17248559295) (lf 17248559295)) (node (lf 15101305037) (lf 6789149491433807593480) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466033208) (lf 8781532987974186729532) (lf 13872496543863466033208) (lf 13872496543863466033208)))))))
set_option maxRecDepth 524288 in
private def p32318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38bc24c8e3f0cf6427c0dc90e706d20dac8508e1aa1cf427c70186ef1c5e439c70490b11c3a0fa418a81b305360a6471e8de30d12015c0f388b910ae23b41cd50e7a13e42c470e86ef1c5e0fa470181b306da375c86ec0a10736097486988ec8ddf126471f86ef21b943960dc81d8a1bb38ec33d909f0372076402584db1bad434625e8bf6a12f1e3472046ef9c06126471f8e410cf606cc84f81b90f1a1c6436b86e50dd638f470486890546378c0528261118e216c45d909103fa074a24cce030366427c8588e1d0372126418a8e2f0dde38e411f867103aa00ac6eb8297054a382471e86e1014202c41308897a1a621e2377d09f21a2386c18790b11c3a0c5471788911c4a06cc343820f0dde207471d8e410cee1e3438c86d70dd638241518de3014a4244432c8bb10b6231c13046efa13e42c470e820f0d0e1fe432c90d11c360c3c18a8e2f1122432c6f486ef0d72118486e87cb12ee215c45c8864912306e484b4865a13e42c470e87f90cb2432c6f4820f0d0e1bbc35c846121ba1f2c4bf8865112e25ec42f88ef1121438e20d804b0cfa1112448d09f2162432c4488de8a1bb15442a98e3521b3106c025867d088d1bbe84f90b11c3a1fe432c90cb1bd206e44a9885b12f21f2c2a98e3500961bba448ce251bae0e8401a8e1d041e1a1c0d98345021e001c0f144999c0606cc8658de9213e42c470e90d903fa08fc71c86590ff21a1c24c85510aa638d420d804b0cfa111c23086b921b6254224cce0321b208fc71c8687213e42c470e87f90cb207f43dd90cb1bd2352486e8e350836012c33e84990d6a1ae43aa8461088e111430185650b6639042098852893306cc4a8895310ae216c45c88910932000487150dda1b208fc71c8687213e42c470e87f90cb207f40d990cb1bd200f486e87550d6a25444a9885710b622e4448849921c7001c08850dda19637a401e90d9047e38e4343909f216238743fc81fd0366436c20b8659120625444bb84310d6a1f2c25790e4a1b3432c6f4909f216238748568e35082e199401e855321b238e43fc8687041e43743e590e31172215c481895108621ad4257875521cb1bf438e8e3aa1c73874107868721c306cc0f050df90ca225a86ec20f0d0e06cc4bb90db90ae22e40f050d9a13e435e0dc867103a543563028566a1a7263446250d18366432c6f4909f2162387407d87ab06260be446c8857120625dc86890ad1c6a105c332803d0aa61f1c21787f908c238e472087930da5434684f90b11c3a0c4c0d987ab219637a407d82f911b6216c45d81fd047e38e434381e0a197427c0dc80472196433e71d867703b1433645d898f11b5432e6eb86f9008e427c85881b903b219c433e867b1c6a135425e8e3f1c3a38e43fc8c72a173001c17c44db9c6a12f45fb84d589b6175c26a509f83720a0c14082771c7638946eb8e092172427c71a867d05a6075a864c41b089200a430384a509ad431e0b68184a18b02e4861c961110324dc44050c18b6a42fe3028564a17b21f485dc981120d427e6eb8039050638ec25e8661082e0a0471282771c1242e405086dd036a06e416981d70c7e19ec71f881d0e0e256c4af885710be2314483826308620da41b885531c36427c6f450b981421b740da81b9002e00ac02580471c6a37a420b8661097a02e443c887d10ae217c462890704c610c41b483710aa6386c71f90b78f620c2a858c23b037242b471a90b103a642ce0238de91bae00ac00b8417037218fc32a86710cee19ec71c8e3b1c7e12f42a984311206241c42b885f1172251c43e90b31c1242d605080b8a1670a6c14c82951c7a378c70186d90d02015c0d9863903ce1eac18783091c3542c611d90af83720742856c1b9009619f40ea50ab92be42a64c088b0a14f198c01d81caa14b1ec41bf830aa14719ec850c7b10616005c0ec509f82020c2a4e5c2c70d46272c0ec86771c760acc3b2879d1839427642f894b0c71426e1578720a1331c14462898d12b5425e1bd9095860a0c1c00b863f03b1424e34086b48e430b1c0798a528e3b1c7431e8720a12306d402b81e2a11f2674450508d8f621f4a845d08d2116142427d8aaaa11b422c54e84ff152d2b3e1a7834706a22b3a845caa1154a140c54a4c1380a61a1c0f14bad975a1abc609508984aa093c33886ca922302b42f748fb930a261c47d46d592e62442369c6d50c761b4a843c20b03fe37da839c61320e54216242847d0b353f9e84287690ece3f9a842cf8d0ec63e3a841c6ed0ea542062cd85ef0f66194c40987f6a0ff0e4c83ec819102e194a24cc68703c9124e24c8583092541ee20d855f0cf2112283cc1b90ddf19f40ec46ed8dde1bb42f7416d82da05bc014492392761af64ca89228d771af431486baa0ef265449d45758af615d441750758c26114c250851509e141ce22984f4a0e3205441f506f89421342836c6150fe6205442182b3072141ae40a87b7061541a66fe8e0b041e3852833c8a1133a226248fc82f1152250c4d2438d920a263c48f438b871a17b41c54173826605cc0c949e593ca278c32950658b620d2c3ff5063876a416a830c75d0eb2402a82fc6090b3e17c430f505d95ea31741a28c36a0b704ac0c550599c7a38ec3ad8e128c3716ac30d5057808e076282ac1010611414e0d881c69bab414c01b80311ba9414e732802d1be5) (ReplayFast.packedGroup 6 0xbd413d827d1c4a38ec3ce88931c360dac71782af120f03cc534489381ee090c71c81d11c261d7c4f086d90cae0da41148e03036606e4449839907d6448471787a5064e0c1a449c0f7048638e432b81fd03a2384c0dc8c5b12ba0d6440e83070f6238fa17ac0f704520bd470d89071126090c71c81d11c2638f43af82af1c5e25ec13e82670f3a31224bdc0f7048638e40e88e13120e38f43af82f51c362fc45fe837f0f4238941f5841117e5224e0e88893058a0e045f8490785ea386c07b82431c7208a47018687036607f40e88e130de20acc6f1805703c622e442b88cf056238bc4498bf106fe38941f582cd0eaa1d9471d88ed8cee1c62449c1d104ce03cc52d42f581ee07f41148e03048638e434382f510ae22e4483437d9126260447742f581ee08a470182f5062e38bc121888f11da38e40e88e130e422fc4015804b008e0df41c18e35092637a45fa80fb0222108c0c28607213523b607b82f5061e090c71c81fd03a2384c13d827d1c4a38ec6eb876511da43a46f442f592f603dc1218e390452380c34381b303fa074470981b905ee43ac17a862d0c6a1eac6f480071c7e011c0f2867b03b222e413e88571c76375c4ad876521dd25ee07b81fd0452380c1218e390d0e236c42d88bb120d23b6476888f01f600d44bcc10f073604fc49ac3e706c1241e0d981e103c60c5c02b8e2f055e378a46cc689225121860d9831503c2077c34480571c7a0acc6f144cf8e3239043aa87730f0a38f471c87f921250ff64bc898f12a50e8620b86650aa610c20e9c1b920ad03e626784c90bdd03de87b8e3f2222389486a9113002e00ac02580471bae38d46f480f7103a38ec33b91111c4a43dc71f90d52226005c0158dd7009638d40238de901ee390440e8e3b1c3a074470981b907421e943d580f91c3638bc18583eb03a60da413e839b10c238221d0d1111c4a43dc71f90d52226005c0158dd7009638d40238de901ee390440e8e3b0aa6074470981b903a609f470481b510c20ff471783a11c3603ec1b8811105f6223c3d4c98d11b10ff61f5836d07350e8686a8e411c3a0ff4193835e81ef154c3328e1d03a2384c0dc8d4b1a8e03dc1d0839f07d60da471780f912fe03ec70d8327060903e60dc87a50f56386c193830881ef154c332841711de217c449890712f60444089842f08621f2407b80f90b5e12ec25987a90ba224d444fc14910d721ac44f5129856238f2893c5e909ad25fe3e4811121be25fa892c8dd1302232243fc7c9095e21fa890c6d90d0244820ebc1b903ad4486381863912b626344a341d78ce2075a889d1111c4a43dc71f81b921f2075c33886771c72124c71d881d1776319c3588c94a1ab444c87b8e3f03a2384c72091251c721e146a481d11c2643dc71f9121008e37a40258e350aa6449471c91130cee4354103911b1c054356023804b21aa2ed2892c22122471fe45dc5121a226447e33b911d8372075a88dc6950d9921fe2a88553089238d2430c0a1036a23b4478885710c2231443f826101721b5c37084af1c7a1dcc38b511588361122889d0f903a2384c8888e2507de43dc71f8e3b103a444c6eb81b91c6a44546f4804703ad446634786cea22f25a44be5115897a00e420b881d0cbe154c1d08431217623ba4aec703059a44344ae511383a2384c3388e3904422eea888d0f71c7e074470990f91c6a199488886710cee38e471d87651bae135425e8bf704f63824883c6dd036a441a888d0f71c7e43e471a8665082e06e40e981d704f60a1c01580471c12375c71d8de9036a028436e84bd0aa6098421888c5131a240a87bc1b90cf643dc8888e2504f6074a888d0f7221609f488882671bae38ec87c8e3509aa12f46205111a1ee442c6eb827d1c7619ec0e881b906d243e40eb8e3509aa005c25e90b71c360dac71782af01e62982887c87b221b263c468510b8cf6440e0dc81d2a1ef19ec0dc81d31c12442c71d86dd03a219ec87b81b521f2375c71a80a1097a1984881510b9c1219ec0dc82871c4a442c1b483711c3642dc00b81d6a217382433d81b903ae375c01580a1036a4294884c8c510ae21e40585107814212f488150a38372428a84ac1b92129441608090b6a2071c144ad910190ae231413050ff9c7a43f615d8de290cb38240fe82290486380c71c868710ca0782433c86712c543ee4c688b884c7028425e909904c543e60dc804b0cfa075a87bce3b1c261d543b290591c7243d634786cca1e7256c38250e9919e43a24e5c4af017122f642f88bc8e4306e40ec867d1c6a19dc71d81d11c26375c26a84bd13961c82878d0ed0dba23344a7c63910ce253a877c705095e12f483d8e34a1db1b7412f50e9859a0f9c0ab8360a1cf1c5c373c6e70dd217ba865c8b9131a233a0fcc653005207e432980290fea42ce09d833ca16306e433d87b103b2005c18450a59bae4286050825ca13f22ec24cc98f118d074624c8227213e42b471a81b903a642cc0e846ef852a382224cd0cb1bd2427c8588e1d0372380c0d984991c7e19ec3778e2f062a428471281d303b207f411f8015002e012c71c8dd70d0e439c0f088bb10b6231c46d90e91c1243ac8528e1aa1d703ec17a50e98142099436b86e10dba38f471d87770e31439e71a8dd706d242dc70d83731c1209d437586f105be38ec26a8e3d097a1d5c63850a18dde)) (q (ReplayFast.packedGroup 6 0x28436e826083b303dc0fe8e1d1c060774717831503a2384c1f6827b1c1206d400581e11172215c46782cd0eaa22ec42d88c71206095433881b91392076415f802b0096011c3478dd71c6a37a484480a12142118413083690c56428c21785531c7d0d5e15d89e086330d5c5f941dd83ba387418c83ff17e50e8e0da88b9118a078c002826086af0f2c1e390948633074470983e707de38941bd83aa83bb002c70e827b03a2380c70481b501ee07f470981dd1c7a1b8418c81e103c6424418780051bc6098446288c710ae216c467896706ae0f9c1f78e25050e0dec0c8905907ca20a4397431984f6382471e86e1036a22ec42d88c704b7016c13041dd81ee002c0e88e1d04f6380c70481b503fa384c0ee830f03c222ec42d88c70576378c05282610dba38ec1438e2501e60fbc1e58a5c83bb09ec70481b503ba42941d1825b06310e8e0dc80f704f6074470481b503ba42941b48305020237a470e81fd1c26098436e8e3b050e38946eb803507de0b2c88780b08637263c43d41dd81ee002c13d8e031c1207f4463885b1176424487e400b83a2387413d8e031c1206d4709862f0c661a2471e831b00160c3c18981dd062a386c7178319118a231c464885710b6217c46788bb10ba0d5c1f78e250746375c07a81010142102e00880351bd10c6613d8e09036a0c621abc0f703a207f41aac2cb1c25002e13d8e090016016e0508dd680b30aec717400b81ee380c3448e3d0c5e09ec70481b503fa0984463885b1176077c02b8de3057638bc701827b03a238240da80f703fa18bc13088c710b622ec0ef805900ae013c462885711ce233c02d8e1b063607343448e3d0d161a3433f82550ce21a8c70e800b1c2606e46a58d4707da0b341ab83550b6215f4493892910da21a44b6891b09d239043b586f9051e2364205802918aa30b4180874d0ca50c6e70186891c7a19fc319862f0c5203dc0e882550ce2387413d8e09036a07f47098bf50056012c0238dd713c238d46f480a10576016c1308e2f1c3623141f68857119e240c16687552112118421785510aa6423471f431984c2029487e400ba0ae0c6c18c8e1b0016008400a827b1c0638240da80f703fa06e41218e3903b21a1c31f81e1061e0c2282bc00b002a2fd60e880f70372095433881d88637002c04d801504f638240da81b906350c66005809b002a09ec70481b503720c6418dc8bb10b6231c13086dd219d0c6604d805b0016005413d81d11c0638240da80f703fa384c0dc81e103c642441878313062e001c6f18e1d1c5e034c12182bb1c7238f43af86e104c2231446388c910ae216c42f88cf12ce2374166872f07ce20a41f2836905f61eac0ec867b1c7d016e13d8e031c1206d407b81fd0c5e18c434382611c72231c464824310b6217c70e88bb11ba0c62005c09b04f6380c70481b501ee07f40058e1b1296231c464885b10be22ec46e805b0c621a1c71c82431c3a0c6618990b903bd016e13d81d10136002c70d894b1192217c46e88c710b6259c45d88c510ae25444678e031c1206d407b81fd1c26352c6a381e103c642441878313062e0c6c18c800700b6378c70e8e2f01a6090c15d8e391c7a1d7c370872f059a20a41f383e506d20bec31687ab0d6e1ad42d6857d0ffe249c4ce8982929709ec70481b5214a09841b886dd1c4a0a1c71d400b84f607445fa800b051d02a646488bd2121002e82b8bf51c4a03dc0e7809b004209ec7018e09036a07f40dc8d491a9a2ff40f081e321220c3c0058de3060a0c240548369102e0e4432587a50f62097415d8e3f119238f442f86e1129618e432c86651c7238d407c90e30d921c5a5fec0f704f638240da81fd03a2384c0dc88b91176215c42d88cf118e42941b4836d060a38bc1938bfd1c39415e5fa8e25013609ec0e88e031c1206d407b81fd1c2618bc34382611c72231412188571c3a233c5fec3ef05952fd607b809b004209ec0e88e031c1206d40fe8e131a96351c1438e3b0dba098446288c710ae216c47388bb07460c3c43281e103be3874344868d0d16015c02c8e3d1bc6035415d8e2f07da0d5c1aa85b11c8215f4205892918aa21a448d84e887470a1c71d80f704f607447018e0903fa384c0dc830506120da41d1837b0f4a1ec47178e3f0cbe2fd43438e39048638741f6831518592fd60da81e3001643c24edc6e11c7921562058e4085eb2154008427b84f607444ed867113c20acc1578e2f05ea1d5482c86eb0e3127860e880f3149d0bd607b89db045a380c17a8e1d03fa074470983ed13c1276e13d82f51c3a03dc0e88e3904aa0aa40f48e2f17de0c4470d90b11c7e1fe45ff43ff87fe390246ccdd71c76106c71a84d5097a276a13dc1d11c260bd470e827b1c4a0fbc13e80f703fa236415982ab055e41647018e2f13c30b34865886091b3074470982f51c3a09ec71283ef01ee09f40fe8de301e626c416588cf10ae22e44498e03045a0ab482c879d14d1224e43080571c5e23640f142f581ee07f40e88e130452090c7018e3903661a1c44982f504f6389415882b31c5e378c1f5805703c625ee45c8721931a233c16542f591261bc417a836901ee090c71c81b904ea0054390495d90b20042449c0f7048638e40e88e131c7a1d7c17a83690372224c5fe879d0cee1bac0ec801504e9224e07b82431c7207447098e3d0ebe) (ReplayFast.packedGroup 6 0x1b84340800e84ff38e470981c90c6a0ca415682ab055238f4717875f04fe18dc712427f9c72384c71e875f037e0c1c325827504fe1e74483463788920fac457910d059918d619481bf00420c120e4c00b1bea06c40e4898d115a18b412d81c68c5b002c6fa86671c7e1ec432a87ce8893002c6fa81b10386102e0058df504b700dc6eb41c99c06384c12d81c887471a2437083a288071b643814381813a02c212dc8c51172002c6fa81b1061e102c0ef862f0d12001402b8e3d1bc609841598e088393380c70981bf03920c14184863f0c961ec471f800b1bea199c1b488c503620e74704838106fe38bc71283eb038a22bc458898f1302234447782cd04b61d5471d82670e310e7646288b904be0974317800503c5096e1b4800b1bea06c48768e0907020dfc7178e2507d620741ce41c9918a384c0df800b1bea06c40108017004e03d40828103020237a401d84030c5a0c1c31f864b0f4a1edc3da87b11c7e199c0e488b1116626044b4895f112a25f412d82750c6a389413f8e3b0222002c6fa86671a9235342a885531c6a111c2249085095e38e43b287048c6b002c6fa86670c6a38ec40e887f0e0d18d60058df5007635246a681110aa2154c71a80f90891096e0058df50362231412d8e088c5b0da40058df51bd200ec0d8825f1c120e041bf8e2f1c4a0fac31681c28807002c6fa81011bd200ec46288b91c06384c0d8862b0c5e07840f1800500ae378c2018369099e38241c0837f1c5e38941f581c90c5b22c44c088ef0735133e0d8825c880704046f480211c2606fc183863f099e38ec0058df5007606c431581c91162260443e88af131e234436b862d1c121b8471e825d057638bc1b683af077638942018b51032a0d82316c00b1bea00ec15782751c5e09fc6eb8e2507d602e416684af0eaa1c5a267c6dd0db238241598e3c8817002c6fa81b1061e0ca470181ff03c10776050800b1bea00dc71781b1115a0774130825d0c561b741b4836d06e6414c71d8e251c3607f414281bf1c26085c10981ff1c7238747018695065207ec202c01d06090776456800b1bea00dc71781b11a923534464885f11ba077470181cb038618b432a86630cba19a40fe81ff040238ec71c8e351c2638743c482850da61b34712847d090a1914324869106da166c2028e1b062e0bda202c32b02060c220adc66f06be0d9c195832d02b60f1e842859b0d261b4213dc5b50b350776456800b1bea00dc71781dd1c7209ec1e38e1a87ff1dc436743c78d2a06ec0058df50362072c0e186550cc6199c33481fd1c7638fc71a87b10836194c38586cc84f7077471c8695037622b40058df5006e06c41b981cb038618b432a86630cce19a40fe82f705f638ec71f8e35061e03ec0fd8de9002641ec38986cc83bb22b40058df5006e07460d8865d039503de03481fa80b3012483d400b83a2384c07b81fd04f638240da800b0452387402c8e2507de0774717836d214a0d5e39088c486330ae46f141dd9bae074470980f7001608a470e80591c4a0fbc1168e3904f638240fe80a10632231442b88cf059a1d7c0ee4319801609ec70481b50632098202cc0f700b2002c1168e3904f638240da81fd03a2384c1438e3b1bae1b743b280a104c2231442b8355919e0b3a02cc00b04f6382402c86e11c7a0ae44f043198dc2077615b8e3c80b303dc00582291c3a074470981dd1c5e0fb402c8e2510aa2fca0eec00b056a2782007c261001e18e20ecc98112a905de372871880b705e40bb802880b3074470980f7001608a470e83ef072e09ec7048bf300b2386c1b88bf1078e0e2a02cc1d11c2603dc00582291c3a0fbc1168e3904f638240da81fd063238bc1b6825f03d2231485888571c7e233c4a88659059a1d7c3b28e3d1c7619dc37284ce8017074470980f703fa09ec7048e030016090c71c868706ae0e8c42b88cf03ba380c07b800b048638e434381fd04f638240e881b506ae375c0508261118e216c45d90911bc6384c02d8e2503b20fac02c41d981ee07f413d8e091c06074400582431c721a1c1ab83a310ae233c1aa405b8016076402d83ff17e5076607b81fd04f6382470181d10016090c71c868706ae0e8c42b895b12a2384c1438e3b1bae1d9432b91070d6e1c1471a8461095e438a02dc1d90016016c193889080b7002c13d81d106ae38240da80f71c5e0af4202805b10c910161da8b49019e293a1abc27b1c121b5c36e86e11c7638f433b83571c821dcc38c43ff880a39021abc27b1c121b8471e86dd1c7618dc0ec8e0301ee002c1218e390d0e06d40fe82871c4a375c05083571c5e0aec6f18057212222ec5fe885b01ea040442c840a86af09ec0e88e09036a384c1b683eb21b9076670d8e0301ee07f413d8e09036a074400582431c721a1c0ec88c710b622ec0f083171c5e42446f188c510ae233c70982bb03bb38f43af82ce83b3380c07b800b048638e4343827b1c1206d40fe81dd03b20dcc717825b04f6382437083571c7907660da825f04ba18d4002800d03c6433417d400b84f607447018e09036a03dc0fe8e1d04aa19c400581d91c360c4c0f088bb10b6231c46d81dd04f638240da81d31bd203ec17c863504b5077613d8e0900b6252a0ecc00b1c3a09ec7018e09036a03dc0fe81dd1c5e0c540f088bb10b6231c0ec90a506da38941438dd71c76))) (q (q (ReplayFast.packedGroup 6 0x3d60ad800f1c3a002c6fa81b103ba03d4704425b837e44120eec00f1c3a002c6fa81dd04b6380a0eec00b1bea38940d8829f053a378c71780a506da0974462898d03ba375a1c3ce3d1bc6074637081c882b70e1c701815b1c120a740e8438782b638240078e1d001637d412dc20104b60a8c17ecde3038b015c0d882fd03c618a431781c50ee6072217ec1b1117222ec4c6898f115a231c0e2862b0391096e0058df5040206c4717831503a2389426781e1931a22b422441d1801637d40d882851c76103c6eb41cb92d223c20e4c0a504c1056e0078e1d001637d40d880f584f238ec6eb8663006e072c456898d1172009e0058df5052a0a5c7018e2f04022182007c00f078e072407a83291c060c9c717802705fe0cb4195830f001e056c0f08e09001637d40d881d1115a263445c829b0c6d07460058df51bd200ec0d88d491a9a07420f0c00b1bea37a401d8e25036235246a684cf131a22b40e8c1cb03a2199c71c81e11c7d056e0e48e2501ea0ca470183271c5e0c3c007800b1bea06c412d815b04f238246eb84cf131a07720adcd4d1a92003c01381c904b60bf471a83871c1203d41948e03064e38bc712830f001637d40d884cf131a22b420581d11c7209240ad43878cea0e1c1c486eb01f21c7a17ec1c91c4a03d41948e03064e38bc187800b1bea06c4334803f05fa382421888ad131a133e45c88c5099d10c600588551be90bf607a83291c060c3c007800b1bea00fc33481b105360a6471e8de30d12015c0f388b9131a22b40e5425b8392389407a83291c060c9c717802705fa0cb4195830f037e002c6fa81b11c76096c456898d117223142678dd71c1218b426d830f08361c0c13884308e07389471d855f1c7e1b4640e8c008c5b002c6fa81b101ea0c3c0e48e251c76096c456898d118a0ca470183271c5e22e42678e0904ce009a218c00b1bea06c40248029009e1c0c0f3866f0d0e38e212dc00b1bea096c0058df50cc621521bfc417097a10c20e4c02706d2003c316837f1c1207246eb41e18cda07820e4c00b1bea00dc36840f5801637d407a87b71c7e199c0138369001e375c01b81c90e4238920e4c00b1bea375c01b81c91c7603d43db8e3f0cce009c1b481b1103a1e923b9d0d311590726013877302e207223dbc1bf0f620c223b9c0f504ff06fc3db83088393003c0058df51a92353413f84af01f238d46eb8669007e1dcc0e44859926e24220e4c00b1bea06c405c81c910f91dce050809d1c120a646f1427f804e0da40078773050a09e41c88e091bae21640058df5006e2324466898111ea22c44b181d11c72003c1248e2501ea06fc18487b104fe38fa42dd0fb115921660058df503620a944ed825e83a3002c0e88df490ab06c40e547a5839622c44c088ef073d1dce07a800f037e0c2431f864b212e1c6a07ac1011bd2009c18180f506d21dcc71287a51c76215471f88578ce61f3a42ac00b1bea00ec0d88667039622c4459898112d223bc44a89788f4b04046f480f5001e1e9409f836105b60d8a3d2c00b1bea06c485388b312d2225401d810e8ee7002c6fa81011bd200ec0138369001e18b4390c37f1c121b460058df50362072c456898d118a097c12e86e1014a38f41538de2881f1b74050910103b9078612481e0804f003c01383c7881e39020f0c7d306ce18142db83c70ac5009e36883291c060c3c00781bf001637d40d88027061642dc71f866703c2096c0e541e1801637d40d888ad131a22e40f086450c7e092436687931c81009e36883291c060cb4195830f001637d40d88017004e03d408083011bd200ec3908e3f0ee61f4c2a88111112a25a4459862d03951dce0058df50362195433681cb1c7222b4343820521b51c860058df5007606c433381cb115a22cc4c689691172225408885510aa638d4381866f03c11c0e0058df5036235246a68447210a078671c8687040a0782368c1bf001637d40d88307060a1ec407a81011c7e37a4333803b039622cc4b48895021e04fc1b0468d8d0e1ae231bc2991c7a378c344805703cd133e1b6825f04ba18bc00281e688071a44329431988ae00a213fc6450c7e1b340058df50cce1d543be87891c7a38ec40e84028207105c2a9842e801f384c0058df5001e07fc70181fd065206fc10b8e390d2a07ec0338069003a35246a68103061107264c088b10395040e31f87b50b360d8c2dd86d0801f06fc0058df503620724194810306d218dc704827f0d1a07ec11b862d1c721c0c3d28721115a26344628947099e003c05283191c791c860058df50e3306c40e24703801637d40df81b120aa1c0c6f48e3d00760ae40e38de3115a02944c688c504b91a360058df50c8a1a6c34a8e3d1c721974381427f86d201943468de30f6209fc71f46379c26072408182ad05520dfc71e8e2f1c4a18dc3aa90590ebe38e43358707846e446a381c1bf001637d40d886e104be23244c088b1038e00ec82a8de88d1b0ca4202c1bf003a0c2213fc00b1bea199c0d880a504ba0416464898111620712081c1c9065206fc0828405020504160e48329037e191418341039c26072419481bf001637d40d88d4d03f608dc71c865d04fe382418383050f4a041408181011bd200ec0e188ad115e26344c788c5128e23440078e3d056e0ae471781931bc6029426782cb0c6b0ec41d78b4c801f) (ReplayFast.packedGroup 6 0x183441950658fc24192831c60f20c5258e0df89628813152420443a1807a0e820e8c1b503a141c60df90b6a0d718548384e1b837e41aa220c41b0881111e20d84468f7315343dc41078a9e041a0eac1b903a907ee0dd81fa8c4f184431345678a92159a2b1c5490ac512b620f84ac8887106c221444588361112278c61309e1117e20e845e84eb06f413a44f38c2613ca277c61309dd13d630984f489ef184c27b48438c2a210a41dc615107520fe30a883e8017002c70d430b837e0c2a186c1bf06190c260df8308860b06fc1824307837e0c1a82ac1bf20a920f630a883c90831854420505787a6415a4f0c7ed13c105ce30b8172a1fb011426950f782720f740c9c6170325026630a83ad013143c60c485cd09c943be24e84bea1d7007408f461b8b5618240a48bfd0c3543a62d5905f113f227c4a250dd81da025a4b7c6450d99243e4b7890ea13719c436746ef8c2a205437746b18b620d4c03786b12135187e304861ea0ef048c83b42b58b620d4c03786b102920ad440048fb8c1e048c0c543f191f60fc24edc10913b5436e4c3890e82872ff40a150d586ba3f52867c5af0291426e84d81489c07183470150c189f6306a701c80f1c05266e4ce860d133620ba851c6150e8e428a46ec98111b942fe26788008e071c0c2b6856b123d25f637c897ca17316a440783bf0e0542963f08800a1470f8c41f45578a86155a6fac60f1be9426e2bd8800a12f1ab43588c10a12b113423b496f930e25ba450c8a1133a260c4004863802224dc431487f8c1e21fa849c123028d416e30783c120b5382630a8e089233267448c508d8d1e1d4a0a5c2c914ad050e0a5856d028515862a48560878f15241e3508991fe0fe24b8c97312e141ee3568800a0d33d3c1129068a0ef20343ee90588957183c25544498762048c1f984490f6d419e1ea817520da415a82cc3bf123f183448f43378b620cda43dc60d10f5415e30b813902ea064a17ec7f30c2a0bf271fc4a10bdd0bf61ea82fd102a38e44214e3b85720d9c19e4e398e8e214a6a5c6090bea201c6a54337828e0ad43ff4335866a166419b491f923e062a71ac5430f86156270ec39907e538261ea82fc9c071f741d9887a9beb062c22483f68c6f18242d485f50c6d37a62a490c091d7265447548e1933a23826f1c74b1325249e4ce89270af9264e3f687f10ca521a61da88691325236646c83f69283152485f49018b9e224a297c6110a5e16e4313486991420e6443448ff920223fa463c9410732231a6ebc9a3123b25cc48e4d4d8a5a135a6a5c82f118a187a2d6c5ad1a931aac4004891a0fa22426a3c54d0bdd22461e8838f07220bfc4484c098d2a1b3a483c8f711fa26744a188a11282241c0c5487f90fe048c4a2818b1157240445548e3930e238a5fec93d1137261c44d44ab8956062a463c8c707e52fd647b88fd133a250c45089410316171430f486d876e21b445848db91b622825d5c8131022194a4f0c54d10221ee2454c8a9118e0fd22b2c5490c0615924edc5490ac9272630381848ac310cc2b0499382561eda4bec49b09b125e62a4856092cf250c4a0496382020c124aad067028d252e09187b6921318541f180998e8e210204bc097002602621ffc68f0cd60ffa483c56d0c3d23c63a5874f0ca5239e406839910451cfe39c873f0ca51c0e306870291b7267449c47038c3e24e44ce88a113361c0a390c60d0e4123664a088c7928623f2462c939117326744cd48b18c1a1fa41db882e913b24e482f48938c1a1fa41e0882e912309cc329487f8b56187a43dc82f10db266c434c99d11ee0fca390c5f5081e1c844c9856b132a24ec30f411982320454014486588a6125a430c62d1045217e4ca89928f6f183c1d8816903151e96491905e8e431834403840f105e264c4ca899e8e07062c2bd882e8ddf0f6441e46379046187c316d0771325136e4a188a8899f25044a1898889570fcc224c8a1133a23da218c1310fe60ce2207c8071045102e25585ee838f00fc0e344098b6a18142b143c78c0610cc2b143a386a216c40a4439d80ea22e44c6886e870f1a7c34e859a85fb20543f9883c81ef06ec34f80f6856b26244a1889c83c319e42af87d6838b19ac366415b8cda1b32082c98f10f60e0207ac1b106e643b2013c6450f9d003e32587ce8017002c6fa81b1001e38740138e13042603d4456898d1172056c70181051c5e071470482af1126378a0e2c1051c5e056c70180f5115a26340078e1d001637d40138e1304260e8c0e290fe82b7041471780f5115a2634462800b1bea06c415482b7056a0e1c704410581ea22bc4c788d1001e38740058df5004e384c10983ed059503d60078e1d001637d40138e1304261122013c02701ea3822013c297004d03d601380f5001637d414e82a305fa380a07ac027001e38740058df504020a747014027878e009c07a800f1c3a2fcc5d4834f17fd009e0ad8369001637d40d881fd004e38240828e0303c20e72082c1fd004e38240ad8369001637d40d882331c7219741508e3d0dc2041412f415b82b60f1e2098e4082b7056c712800f1c3a38bc1f480f518120db470483c703fa009e22488ad131a22e401343c7801e387407a83e9001637d45d58c0904020db43778e0282b703d40ad8e4083bb1e24335869504661b320adc4090755009e00780271c39)) (q (ReplayFast.packedGroup 6 0xd641a08af515e22bbc5738af7163e1f843e191ab0ffd236e46d90b6819b116c06684f0a44746ac83252218cba414c90fc85b03c5487600b8308a407022c901521b8fd2352a8c2d18508594866133828ea42f1adc03a921590ea255a909c4ed0a7548463dd8336a41f17a441f41378e5620ca099c1370265483637e880d104924ae4958996a41705a41dd89558256255485b520984ea0acc903c81310854816854887ca4071b242998492a4031f0c63f51f9a40247e461d5201a402313c1dd8b62a4030ef41e08b4ea3f347e461551ff81fa04f2875c01321d547f6023867b21c947ee00a8021023d47e61df8b4c963f16a458f51f78246255447d51f5809244528f9c5c30c3d2c7e2d185b1163d1a4e34986910b3534ce2f8855896472c8c2d58d32a3e319ec3e951ef922a130a8f6c1b5038d472e8e5861c94f31f743f08a78a3d7049c0a351e98ffe133c30e51e78b6224dc44d88010af6051a8f2c815232e20f43da9054a3c7029412e51e18b8a170c48f51df84ce0e428eec267072509be1378652a3b7049c19b51d9986e1f0c61c51d78932234228ec4530a3a125a8eac3b5025625cc1f951d38a5203ca8cbc171232d474621d811d0811473e27a85830c4d47364338704a397266c49c51c98f861ffa88dc0bd2235462e1ac918a8b43217c45145578b42155a886c2db2219471e055802891db1bac47651c58f1e189a8e1c5210e921e828e0c7f3236946fe3a3883ea37b416c49c51bb8a2e13ca8dcc6b703b223ba8dbc35905da10528dac747108146868d0861ea367211c8d8c3c9235f1d1c83551ada1e246ae267905ea35317c430e51a78e8a13ba46dc8db20bd46961e787511081468e2cc819283e707cc01451a1877605a449c908f216d467e0b483bf101e1c0a8cec17103091b1e36186c70ca5466e3728652a33324bc42c842ca32b00548ca5197902a0e3a8cac607218d464e85e842ca3230d4c3568802a31f058c0c2518d84e60e428c1d18317e5462e16d8414a3130f345d5883c90bb05a442e5187842a3e4a8c2c90b116d460e0d28a4ea30319d4222517f901a24a28bec9670c3d1ebe3d787cea2f720544215179932e259c31051778bd6135a8bac679088d45ce22690a0a2e3111c33a84d6a2df064c06bc0d301ae00a2837c51720dd43ce31c90f2a2db0f54421516b83d601aa8b4c2ff0f71459e2c1859702c1459633e9114a2c7247449f516189fa42828afc0bd058e03ca8aec3bb02d242da8a3c6e50e35229e2ca84f68dab1b54453485d877e23ea306c60d024e1fa442e89a51059375e2718dd7105911e62d787bb0ace108423c914708e902460228090a2b701740485155900e1f748aa5159900e20b28abc57b0ffd4556395882ca2a7128c32951518b9620b28a7c5cf105d416e84788b91203240482d514d8fe60f7c41e498d8b66263239dc4a70e7613ba8a5c8070fba20b28a4c3d12041451e2bc87f90291451640791438fba20ba4edc7bb13b542961a590a4a283108c491513f894a134a89ec1270696052289dc7dd1a9544e622684e4a26f011422149878276261a89ac0d109e5253e84789390c3d248e2f887c320be248c2aa4925918a187a48bc94f0595155e2118557097e245c4924133826600a2899c7dd2263201c417512f8b56188a896c0af005144ae33c8444a253128427747d7889a13a23e8c7d70c7e1f42890c65d20a5446e39181e9058942ce0f790b2a20f00b488350a7926e429c864842122271eec2b3511190a63822886c1e904a9441e1c0888111aa0b2a882c2f5111d43c63e19064929f253c46b5079809641e2876c4cf0c4543263558802a173423c49c8622a14f436c49b86ab08e615dc40050a1893a138a843c049088941de0679056a0db131c2f74c13802221f25fac8b5133b220405d4995805e042c03a894710e1263e031859a931b17f43134987826a00a24c2c0492191260630590f084c7198413149738c122fd2483c609120d25ae0b4907692d305a485c496587a241b20e3c669038d07260d981c886ff19841bf495d8412421a4acc211182525360da90a0929306d487649438362429a0c6c60f0319077e0d981de8c47182431142f9836e0be217bc1b705ed0bee0db82fa83c706cc0f141e78366079a130c1b504c109760da825c84bf06d412f4265836a0992216c417085910be20b842e8857105c21544e58c1613922acc5430ab115562a185548c431824310482f8c1a20ba0c4c60f0311063e307818e90631834418482d8c1a20b2275c60b09d513a630584e889c7182c27144e78c16139a0e1c1b1038524ae4a1892a90bb250c42e49139286244a008c981002121ce4c08872925b263c4964947931e2572482c98f120922be4c788ae922f25cc48b457d930e15f249bc987130924364ca890c922b265448a4929933a24a2474c99d11d123d647a896a926723d44ac490b91ea242a490c9371241222e49b888a90eb24dc43a48f392d223ca44ac969112918e64c6863888a3263422842f5931a0bd2498c98d12c922164c688848c73251c31c492f929a18e2496c9490c71174649885d0925724cc2e84929925a1742486c92f0ba115f6494857c90bb24ac2be4451921a1142008c85d002144063ee9059901e05a482c50ff8d0e07960d981e4a16f04ac0c5c60f03151876304861c8ac316d430185609067) (ReplayFast.packedGroup 6 0x4a7e9028380a53b1274403891ca5371e140e25299891a024a46ec8ef11ba0bda94bc037013a4a5693c8854a527191c0fb8028a523018402e82c09b5b36b46dc41f384d207ca947ca35251b0ec4542527b8c2a185c93d928d077a49d45c5528da4f6185430b8b67195e4a2e1df8c9aa51323243448057117a079a943c6951b1f01840fd4d6f8dba09826b6c6d90e0935a602080929abf35b46b48d5f042e35ba6b4c20b03fe35a26b6cd651b1e08146b6528580a201d2941c05100e14a068548d66a4ff118429a527d90b6499293dc61724f62d961dc83b707662d9293dc6150c2e49ec65183b116dd49ee30a8617075e0ed45bf5279a40a02c2931c881070136b66d683ef1b2947762f085df0c2a185c8ee83e4803f007c3294bcf910202c25a3c6150c2e498c30a8617168e2cec5b8c3bf179d2d1e30a861707620ecc5a343bd87820ef45b8527780a6497293ac3bb199d49ce18a90e0a4e322bc46882cea4df0294130526d80a60792935c4710d6d49a63708260a4cf1d7c34086b6a4cb015c92e526397862ce45e3c3b9178d498602b81e2a1970014865525f917a078a92ec68903c5475e05291d6a4b71d543a052598e1a194a92bc0570d0e078a8d4c59f2351369e49988c29b17290427e8a3e9acf00dc0e147738ee6098218fc31f1b4e362c10b8d66863f0c7c6c7821b1ac90c7e10982211ad10c7618f857b0639495610b821d1c15494e01c842d217a02ca928c03120a5493e33b827d0e3d42ae331924b21561c12912c6812449493605091d6a44b1974912924b806e414a924c48321c5475e37082cf23ae0982922c0572489491e167910f016949163439243859e432e86581e2a48318a43178704a0af028413044e5889a14042724d2381b6415a68ecd1d1a3214046914d158a1614142868d149a3b13f42838d1c8e831b9438b44ef81c614fa22cc74108b213ba91fc6030942145c387843d09a1458e244866f008a111a4d1c5a70c452476282872b123a20b42b585770c3a458c271491d9346269448e896709c615a430e523d808a19bc24484449fbf3f847c587651fbd48be375867704fa1c6a915c27d2455425e08d85629bfb11843654c27984e085c10582231bd5309e613821d040a37f2613d22f1bd92eb65d49097175a309a91dc2050e3148e63b881c4a46f0554047523582f617ba919c20504163c5a918c03b007e00dc72f4f7d86e23df21a4c349217d0d8e02a8362813302641b1522f84223c0285fc5a90d5a42fc30f522d847a42ba915c677220548a69029052a4471a443fb451d8d921472901c5f30c39026604c819923df069451051bf8f4613b43cd50ed84ce43923a5cb5f0fc22d3204cc1a9098211448768099220a0694537435ba20a2be204cc09906b646fc57981a9098246f42fa845121da1f8420885a900aa0d0430f89eb127224f4576908f126e45744008ae90d460f243a549bb8c0a25e23a5d15d15d2205441e859520d616d44dd89b9141a1d2c0458993087212528dfc41100aa15440d484c10c1211442d490ed0fc204ac1a091bd0bea187c49e889b029224e484788e123b6319c20c83ad013245748f791bf13b547be2c285b5107a205462489eb187d46fe3028054813306a426091bd0bea1144876812b0fc210442d4860900aa15441a082ed23de187449c893d211e238444d91db2406026463381490bb210641d691bea4070d0422881a9098246f42d490ed0bea0d6c20882ed23de187449c908f22ba46c457451ef89f21f842d4861f127a24dc40086a30e8e1e828f0c433240502663f0812b127223848ed893d1136423c2d486090aa2276c63381490b0a026420c51bd834a29b2882c12b0fc216a41e091e10b9346f430f4419805e23ec0c785c902ce0594028857d0222106488251a1a3422ba2876c3590fbd35262fa85f318e9276e49b889b13b527ae2d4850d21da35221e3c5b50ac20f1c3dd810913d5476e0d981b70645474e8f7893aa1d3225408850b7837e06f41c589d29bc71d448354c678b62051a4edc5b120ca276c0a349eb8fc2476a4f3c7cf0cf2158a4e8c5d90bb60e424e6c4a9005126562da83c692031ba425647c59326210237dc0c9019600a202ac1a900aa13060d28a66893f2034411405580aa11460d28a6a88972eac175c83d1bc620fa02ac901068242dc37d83591872049c3f089e713d617c42a1844b0b5618240fe922320be43a43df87c5127224ec49e806d1232249c48a8937113601548528d49028e1a94633810d0aa629b403a899505d621bc31c8451093e1c9c28284e7017a02748e984c118e9240637d90b706b21f0c91187df834a29623edc5ab0c3d112e22586fb834a2992183c63f060d186e28385f50b56182430d8147005e119c23789270b8e151c25f86fb125e437c088444ba16e16ac1ac834103fa17c482f893b127a1af442f893708961f0c87887ff0aaa156440189cd13a215ec3ed87df021a2404234846f0c35240632d86b712a2254c31c8905101610b437d881e8897417c49e8937127222e48478543216e16ac3048359068230e464887e1024e4294493922b089616140cc8b6122ba24046268c99244f20541e488471079112e22586a30be2489c6338465245148ae64885f12456319c2998a6ca45713e4914c4670c35489e24b806d21d1489635b91ab926622da85bc1a906b6)))) (q (q (q (ReplayFast.packedGroup 6 0x99c161437d86fa13024f3c7dd194525fe2918749226925a613382be8f9f1814353c9e71281151606c802886fb47bc1be930f0a8a186e0d28a0c8a8b25a40d285a906964bc449e889b212644f4017893720ca429432c87e1025624e484785f30b92182430d86a708ce249c2a185450a8e25fa353cd2122ba211c8d88cd08c374bc449e893720ca429432c834b0fc204ac49c88e123b6423c8ae889b127624542f985a90b9243c43de87cf0c0a276c2c291450d4e26d430d5145987e489c6344969a5e224f449b90650f7637a40d285a906964bc449e87e1025624e447091db211e17cc2e48a6d0f9f16a41a5889b212644f48ae893702561f8430490f1188a106464283ad108e46ba1bed1ef261e0df43e78968a28319ec97e49698be62b9c8a0860508522be44b4919d15d145065778aed22822bda3e7c1a5261e1f7c1be810f0852048c9808a5b220229ba087ca6d08521f3c0878a648f9f32148a08c6886fb47bc0d2837c8dff313c9818c8488130efc8a2437d8be629641be86051bd2102420d8439233a1bfc3e7918915f2467c57446ff94da1eec23087cf231229bc978893b10be24e484785f30dfd46e60f48fcb067946263f786510c8a211c8c4437d94b20df457b91b915d24c0c57751b9a3822be40878aee955b1b24886485d83d202f496f437d94b229b49788939211e11848dc93110f86311442e92b1155a0eb41be5311a5e224ec42f8939211e17cc2148aad0dff217437f4aad955a4c0c62751b9a6220da4978893b10be11842f993130dff201c37f91b8a627470453753118f8629928dcc5a90be646e28e0c8471c1146761d2919c8e731f0c61846ff8dfe207a385c70b0ca50dbe30a88470792205483589110bde1ce43a284ac821f043c8a0836ea28b1f748a1913325e6203c5834427877e45120f9c2c503e60b0a1b7c5f30b52187c49d885f127222e430487c3124644cc403840f084e01ec1b791b9927a24dc49d885f127222e43ee8807081e1ffc3fd882d07360d4c34091b888530f341bec8472381043e3e188070b5217cc304861f12464c0c31b893b08521af403d8e3502ca0e6c1be810ea61f4c1c62d51f58cea47d2258c061012501ee42f86bd0bf6168c3e18555096201ea986c67b0f9d4c2e1c58329057d4c263a888430bd24c1627984f708a614fa903c6730e82481c38b46ed8bde1bb498249118c2a20544888390a60f069453453058ea212b2981c5fb0b52187c2a189230f8624ec42f89390c1e17ec0b4880d125212c6258881ea6030e940b8860503094bfe1a59092a5fb1ebc3e782ff071d4bee8718566a5f3141c54e520d8b6e4832886c35922194bde2f68184a5eb441461a4271837a07e6139827103f14bce95d882ea5e317cc3ed52efa1264af65fe87daa0b316142c392bc9947048c82c4b6f876a0ec46514b6596ca2dbc5bf52ed87321122505c2c914154bae1648ba892ab423c45c92ea9127049c0a389551132173c45c88929beb045c08e802893371f741dc83f71bea23dc2e7899aa5d70ee4974d1430b9e23ea973d08f117206342e79142a5cb16c41a88800a5c712f47d352e18d821b145d552df8e8e0f7c16252dd87b220547bd52db8fc21f7465752d998be1f0c62b4fcb85a607a44c3826905793dee0b883a723bd3dc67b88f7b1f960dc47fb4f71a5b23ddc1b58f70a5b30dcc1b68fc6a5af0a8414e8842a25740dc2db912b241904b60968106895305bc25480ae9fbb162c2a6830b06753bce7f88ef30aa63f72922c3b907662d3a5b7c3b116dd1bbe1ec86ef1c7245ea486cf811f9e0dc480448038a1613fc554407b8a8617dc486407980f2000403d47fd8ffa15ac401517f82d245fa906c11b12812dbe1d783b316dd3f9e105924486931f841a44fdf9fce3f7a904c5fb241946460559208a283169c8a050c98b62464268ec5a721911c6e375871a877b0edc1de4d159a2a347296ac66d21e948de0209236a4ab086c92a524f8dd6493a91dc65d24752c8e58f8b229247167c49150a58b6242926a6c6071a9944f62d8913c904f19e44135239900e22c2916c68f247144fe021922c838f181c89f41b18362071a1bfc03906fd273640783b322851c0e40383b90e0513d627a84f308b6273213dc54904f54b4e280844d09c515ce847860f101a1edc0b4857312514b46031847f08bd4b3e24e84e4a59b0e64906490f80de243a965c4f70a69425e20d841f0c0e14b42695039933e217c40f50378c0a425a4f2c5b30bfa25e2320c41b0c9e19042db87cf12f1193681b8faf0eb640e2323c6410c9e193432389e4a59314a426952c3847a07524aecc272586257478682151c094b1e1df92c5905e15ee2bd818a87070e0c2f750978b6e425a8e9c5f309fa12748e991a8a587309c70a8f1d04063d3a2b1c6050ac54b0609c833c8e3709e438d52bf86a2319a487c503212a243c3b752bd83d20f4419e48278abe111a410c8210b86209a95dc5c30b9e21fa39ec7430e7a194a95cc1bf037a0e4a921c6f70ca545ae02b924292b306cc4ac45938b1e164c8b552b780c2023a95ac97307ed4a5601b9294a567216c0ef52b182d223ea957c671048a010c0ea528784724a1a956c3b316e54aae45a887500e14aa603a92a790ea22d2952c4bd18154a4e3c482f0803f09ac1349293003e07ea951c2bd0d361d4a950c69b03f5) (ReplayFast.packedGroup 6 0x20f299fc123267d4bae2d493511276217c49c88e9211e17d40b483b107324baa64fc815269d327664f8995193a4d2e28690a6a3cf04248f352eb901a239c2b987b706f206341bb88250f7a1b6c09480a526960be20a5c14b25d6291a9aec66910a922a6454818aa6432014412517389f645ca507c8f12641282e5058a0f26af07a43f983df067925562d483b90fba048c4aa92bb12724d5c48f535b8b524d429acc17113914bee2c485eea3b310cc2da831900fe124265fc8bd24b927ce2198995038e1bda4f5cc8320be24e484791d9072e0f648cb498995ee0d448fb473f86a21122384c34710d11bde8e892fb1be90c863f0812b064109ce40a83e7076a32d44f889f319721bbc30185850fb21fb43f8897913d610f465f873f0ca61c2425182730ded0c8619088e512ce136c9ac4983a62e260c4c4908f12ce4d6683193578b8a187a9a9c5e90bb21ebc21e9352a6ab0eac38984d6a6a719cc26853518bea187a8f4c5a923d14d3e3a39320a69b09243695089a112262a8abc56d22ad4d2e8928260a6931f841a383b502560c9440083f71fce063a9a3c5fb104a172c25f534595ee252c6265343868e4d061a88ae6a67f1f841da92f2a67b0d1c1a88b00a3b331348ae91d8a40744cc901533b8f8629b2976c5a9068e475270dc3b1076a30aa218ce1b08614a2e1e0928a88334bb40d18418a6730e6452d5337a65a17ba28ec08d0a394cd61d38184a6671fcc1ea917aa5db4bb453353318cea1102976c19f083113061e88f7a883313049768418a65f22f443e531f83d2094a28dc5b90a36189a3fec7f307be4c7a356c6ad0ff94cb640a8911072212b637a84aca65741f42f7492f925e00e44315133877244ca37fc7c30dfd4bb60a381a71419051e9768147034e4b7452753298d56429298ec1a714bd0cae195859a908b21148d7c3d9235d0c6620e8318828f4c740d38a6d14de26c40a353278df22082992c34b185945568aa8c54a6470c6c43852eda5da069c53653218fe60f7c42151b58fe60f7c8da531f908a46d2976d31d034e0d449768a5aa37330f40b489d7024623ec0c483ad017a46e298ec1a714b94c6e3f983df10814c66403880d199d4c5e3f083470ffd4c5633586caa5e70d4449b889b11c6429483292bf07460c8419287ab01f64bca989c95900a60e7297bc87500e9070e90281c2a5e70bec86689589c73176497b49dd8bd6061241ec83d1c72210a20ccaf125e6106496e8bfa883327742608c59191a322c0a3c351024616c430787dd0772201c41792e9134226944c1889909b61ffc1d181470f861062988c3d105894ba684788b925d14c0e28f9072a603022c24b456f893a2464494856f21414bce26092f2a33b1d148ce52fd8fe61d1c0f48843102204d2013c63b004d4bee4c3827aa5e731646458af1188e489e1a892eca417178c27b510d8c764432901c7c3190901ee3078169101a01ea900c2790e3947be45c8832a2cb012c8b242578886110487180450cde095a2e8c57d0ba147961a58c388c7b18f432186cca3b7011c88e51b7891a1b4a8d9c04706dd4686080830a9fc71d6c7f1427b88ae09ea8bfd1db188d3fae2c285870675074e33e81d29f1f3e3c7f587611fc145063758716a21b190c38b50ed808e047a82cc81d208d003e31e800e90af0df442b503980ba023a37fc8070dfd319e141871c86b70d6c5784135866a0cf409a830a955b1d4429d44c1835213024f7c80d100e33aa449c7f3108122468ae8afc8fbf3e4c7f7875f1fd11bfe81c91328c971ec4986437d8c7e192c38b435b869630ca19bc60f22fd043e987837d021e0d6c19b43a989fa480a1adc6ff02120ea418787df06b51bfe08483a90b5217cc8d043a982564bc41a58bfd18cd0cde578930f06fa043c19b81090b620d2c1d491b30dfe34ea3efc3a5108e0f248f243a9821e4c3c1be833702120d2c0958c671132423c8ae8ce486df19dc872433795e2042425783a9066e05c41d2834b0b6248042a4860506de323437fc3c111250cde3f0834b02560cda1d4c109069616c49058c46821f4c3c1be84c1021e186a138c2710d8a1b04448427183d209c48a08250821f46f41d487df0b520424978893d1136424c0d2893b0d7a17cc71a8123028a01b41a986ff021e0b844f7410f976a2ab408749ef8b520424978893d1136424c0d28353146e04742d4810925e224f444d909306821f7449c88b9100e20b439183c50246051403681e9221a0afc12786c521d91bfe0d2931287530ea461c81230dfe440462646ff885232621d4c5a902124bc449e889b21260d4c1a08939211e048c37f83a9220230aa1d4cc2b175e30ec95882ed108e0eb45f783a908291bfe978893b0d7a16a42f981091c6a048c49e889b21260d4c1a0893911721bfc3ee92f32202201c1d6882d0e4627544e98bb1188a0b840f4811d022e0cd415f82c5061602ac3f790b300511bfe2d4810925e224f444d909306a61bfc42383cd02fe46dc0d28a368dff048c2d4810925e224f444d814500da424c1a98939211e1bfc62789ed13de2ef408e811702d24ac41768189075a300c05e83a903e644343bc91b684e341640f48979066a094417f867d04e21cf415f51db877e32328e0c67b2239467629184f2a31318146f492fa8f9b19cc3e643cf879e3fe28a2c45b09ed44d630285eea1e3)) (q (ReplayFast.packedGroup 6 0xd8409186070b52183c9a88939127a24dc44d8545021206144ca83970a8e4bb41a892e50746119c6174547827e0d849928c5110020524233c47108ce368449345458b524d4449e889b0246472495f9324878b16a41ac889b127a187c82f85c51a0a4cfc65c435982464afc849834b19590ad609185a90c1e03048e48351069632a2138c955220a30b2087c1f5057d01560d281a1141a068402a81a504e218641f381870eaa043c530427186b206942a381a5034201541ac8545078a0e940b88607024644043ee861907ce061c3aa810f0b52183c8de9351100e030449c908f123222e4416872314ca42dc4db82e10ade298c138899514be0ad42268501146e260405e931084e326dc0b885a90212045c08e91c906820d4c1388a368d4b12848dd40c18b524d4449e893712761af449c87c30ff61ffc1a980c08adf152430984a10a2e11646a343598ade06841ac8af88c37184c71f435980aa06844238359236216b62d48af726a224e48478ae922ba2b9a2b7c1a514de0d6402a81a5108e46c45368a5b02d221fc1dd8a5886b310a402ac1a106b22bcc1ac80550ade4bd4649456f8c3206841f3818706b2043c02a81a50ade212464987dd12d616a49a8893d126e2a0455283a52316291c1a987ff0f761f0c9ab456f86b2069455b451589421454977435986b2068430d435980aa069430c91bd109215bc2fa8a6f0fba25ac52d83a523160d6451b456f94de151e8828a588a8b048c8808a5a882326542b08109242110262d486ab270e143449e91e7214d0f36804881d207d0f2606a854486932cd42048b068647181c2f584d885b7165403540c18bea16a42a18e351246249c01e865b0d0a118c35b842d017f24144a94055834a068450691bd017e06840d283e70c32061c1e682db018206948de83cd0b524d4449e89370646069405f91bd079a048c2d49351127a226c49b893911c217d41d283c9232e0bcc3e180550c0a29643f0834b13b616b42da8a5e85b729a42d49351127a24dc1d283c9232e0bcc16d8323a0ca296216dc5a926a224f444d8937127223842fa87bb0f8601542b08a5f2652296202aca7305b60d2402a8a4285b7048c53987e106960d2419190a5227a290c0ed86a300da0b6c12a43cd8b5246f49a8893b0d7a24f42fa80bf07920e940d081a507ce18640c38e090822151c06085a9074a0f242fa9351127a24ec35e8547127e25c42b789b513620f34530456f902a45b439187f302e24ae430a87bb0f8629944db8a610a92181428586fd12221dac3558a5f0dee37a22a3c9370a8e29a48648607102a1fcc0b892b9136e28dc8599359021238d45328549122237d22a3c6070fe620540b892b90f761f0c53289b726ae152485989111bea061205fc1a1034a283405f91bc86b30d4c85f40bf834206941f38619030e0d6405f80c1821e2a9205fc3590b524d4449c908f034a296c8ae8a590b524d4449c908f024605a40c492b1075a17d449d885f101a24540d287f30d4a1ef43e080bd0bea186453089b51362142c05f930914c502fe37e880d02d2183c05f80c1093a15bc19b84c3097e1ca43938547125d1a960d2881f0dfa29821e6c3cd0fe61bf428585a926a224fc4b8893d126e24ec42f85f507ce432440f88051016202442187230ed61db435286a9122d0d6698385a926a24cac49c908f22ba069452c85a926a224e48478123265605a40c480bd25620eb40d28fcb0f761f0c1ac87c30f7616a49a8893d26af226c49b8a3714ca1ac42b08a5e86b31fcc1ac90b305b607a49ab8335057a161c0df89b7149e29941348df50ac93f2e2d493511272423c0918169031202f495883ad0bea24ec42f880d127a24dc864881f10461be41cb81a5146e06941ac82db03d24d5c19a81bf136e293c7e581cd05254cae0d28a5aa1fb43f40c2523f8e2a13628c5c3cb231541be3a888929a8f48fc995473b8a2e128422c861308a61cec6a3870f086a41ba6a3c65320fa351a977c60725dd469e29191a68ab3181c2aa8559084204244eec9dd09a5463e084918ea72b0f7c96b833ca51707a412752758cea4452657d28b24ea32ba9c9caeb06a62eca9c8c031271f198c829538da1f6078a988c1e926212bf61a3835115f945b63f9916c904f0124413538b83de01aa9c4d2f108314dce9b98b08a70f143431152bda3ee424c2e292bca70b23d44614bc787622f1a878c3d121e145f68be88fca707011c8575381869e0d44566537f82560ed40c7537d837e06ec19f4b6f87722dba9bdc3b10772334a9bcc6c910a14dde1049276a6eb423c3db5373927222e44e68af8a6e306fc0de838aa6df011c8e0533fa0c64cfc452536d901a17e435e885f0aaa207c21086f909a9033630984a1247e116483e85ef019a016a9b5c66f0d9911d622684fb08e925e633a867312f14da62d08824a6cf21740c450fd8c0e17ac87e816ca6cb17ac6a65363887e134a9b0c52925df10cc269487f8bea21fa8e4c5f525dd168e2d191c8a477427c132517189c22c724bbd17109a51f2691d885b21fd18e631c897687fb1f241fe86b696030ec40b4906325622c029afc1e925bd4bae2fc87c311cd433638485a926a2251447f893d126e24e4470908f0fc20d1c1da812b0642260c831832510020fdc0c787bd02ca015c343820b05f643340f147098e124baa41ec7f307be) (ReplayFast.packedGroup 6 0x6bc84b80690c0e05f4098834902e20e8c09a850107fa2554503856f1a610ff64de856f16390e8e2968433132a135408487130a8e2b8a098c17d127222e40c3861900aa06bc84b8069018216a42fa9133074604c428083fd26e6489c62743fd8c0e05c44f6856f18f90e8e49e889b126e24ec42f90970a5a47844ca856125de04240bf817b0f764d4c2ee85472702239c3ff8ae925721f644f9417d8c320154426894511fe24f444d89391232423c0c381af212e14b4034860707fa062c0be834902e2103c1cb8465140e2cd42b7812306a20e8c69883f900da11348af898088cb255457b440f91360614084854715ed0d2645c908f0692048c4aa87b719dd05f60c3861900aa06bc2968ea11b7a152449e889b1276217c49c88b9123201a430384af0bea44cc207839702fe05f477d803508ca126c2f484a10ab2135481f843d087e15c42b982e9074e1e7c66d872325a515c644d893721ca3cf433180bb15ca21f435890a9249515662a486f901f2444c41044658c0e35342f786f92641103e296860720120e646278af91806151c084862c87fb14b48f0836727023f920c5c131026b34844aa8b12826324e445c913318d101a602a85a900d24d4462f412d89b21354250853c80d3103c09a819f127a24dc49c908f0182181c02a846500d230f462f83fd18ad01a63f986150262181c2a4920d0b6e40dc08d8641087a10fc3dd80270f9e166c3d786510f6204b40b1816d00d2062c19d412d8fe6185409885ef025a1294250802914f64b44034816922ce062e19f8341075a455c0c5446580aa1564207c0c100aa186417e805502e204d40cf893b10be1af4303846525b2103c02a92d90b5204246998c56881f06141cb8c6118be17d4207446582e2181c906811b0f7606141cb846518bd156649c88b9084d15562a687d2884f31842138c3c88cb17d42078a92826b04d40c4c05518bd04d60c3861900aa06bc49e889b126e24e484780c10c0e1564232836902d20ff46308aeb18ae1fcc09192b103120eb405e883d0bd220449b08c510d622ecc16e935f03d2316c09a8341081111962ac861900aa030463085550eaa214c2324555830e186402a81af018215646308555222233222aac619107a17a42aa8d4c8ab3061c30c8055035e24e445c85a910521f74403884d105a1c8c1fb915518b624f449b852d0aaa1e643cf86a305de4e4c40045558e262fca232ce0918790ff640685f51276217c49c85430f86248c19b881f084225f21fbc0d10a320f1625084f284e317c442f86bd0b521f0c491855908420e5c99384d4818303041e28271219a0e7c6484271878a01541fb8271033e0ff482f8c5707ee16a402a83c504e2067c1fe86230a0a4e1c9a88cf10a2a31521fec93d126e226c1fe846525b2419457544658b52119408492ff15d511964ca8c5087fb1aac8528aea87ef030402a8c5a873f0d1c2d4812b076a25cc1fb92ed219a1f84164839f0c3e188c2e287691142418a1cfc7e1025624e449e908f11c224dc8ae818f064a20041cf80570d0e497c47743218b52260c1a383b506421eac095897307ee43343f0860f0aaa187c82f86230b8a16fc83188a5126e238c2be8801064a119432c868504160ff22aac939127a423c470893726910f1602a8a59033e0f140848ae70a8a30e21e2c05514b2067c1b080c10c3230b49a08571186a0f14303862d132a15449a085a90aaa16b461c893d244e3272316c171266915c6616934106c2186461a8571078b214c3e883c51fe115c64ca860715ce0d442048c048aab4d449c38cb08a8f048c95f4467901a17d49a883c78c5a20921e2c73918710c8e19189c885e717c42aa40c180aa0304179819f15ee2bac8668ae685e701542d48619030e06bc1e28c5f18720d1c88283b525da260c19087bb05e6326490689ea878b09c41acd0cd14b10ad6616915d187909c602a8a5c8183015430c8187027e06bc06087e1187203043f082710a8a042415a922718550ad62d4935112761f84296835908cd0306138852d0eaa181c2d480c123ca317c61c83b525da4af41cb8109056a061482f85eb078a4d8464140c1824612bc2d4860f26a2030449c893d126e226c1e3922709bf433461543c7a64a30b462b83c70a8d11e60c2871326c9119e6548c9b0f864db21acc9950b524d4449e889b21b624dc49d885f1272423c2fa87e10ae214b4091860725b6329464d86b102d2203419b8bbf0312126c17780bd1a9a03cc8ce86f900da329c40f850108f10ad609f8939127a423c44d82b5231e0d621e2c13f267a048c2d481630bd6353438982b5114a423c49b889b127220040a4862308e2305215ad06316023282139c109072e0612138c52d212e09cc3f087d904e218643778c3a84e71d540b883690c0e16a413982b5078a479461c8109030a0e5c8ea8c5e856b048c30384af0c1e0ad40608109030a0e5c62b92ed186109ce13881710246181c2d4846723ca1044139861f0c4617142df84df072e1aa497689f1196215bc2808cb68d53280c678856f0a02340226fc123082205c4303860f030a042484991f7113221ac1d6908f124e262c9b88189100215bc26f84651a3d09ce091817108ce479420885510c0e12bc2d486190c1e24e449e8945126e226c47f87ff06b21eec0848185072e151c9768c9907e609cc6584467827e))) (q (q (ReplayFast.packedGroup 6 0x456060818880ab030403d810900d2015462f81150237067c536411586422bdc30c812312aa4afc44d893d25e232d417e8d28818301ec08485a90bea4d4449d86bd1c6a030408a870907fa046c6224115818217d42d4807b02124d4449d86bd1c6a015409885a926a224ec2fa8939211e0ad408486bd1c6a22e4575842723921fcc1a0939317e6276462b811d237103062fa85a900f604249a8893b0d7a38d449e889b127222e40bd817f030201a402a8619018243348998547022a2b9c5778af90a92051208ac07b018243342fa85a902124d4449d86bd1c6a24e445c80550c32046c618811522663212060c07b00aa030409a819f15d5051630a88151c120f548b685ef10a61d14996413580aa01ec2fa85a902124d4449d86bd1c6a18640c381af0263046c62b40c18bea16a4084935112761af471a893d1136015430c8187027e048c8e481af028a0d0403685452726275c4ec8c57022e04741e882dd03d21bec127833504aa0af417f867103f101ee03485a9026a067c03d813104f6030458b8b070be6043c30f40c198ea03049c4427b826a04c40cf8af700f60c8409880550c3209ec40a883d187109ee03d8955193204c603d8135033e01a402a81310b524d44384827b15d216a49a8893d113624dc49d885f1272246438485f50c320d6441e88050bd220446208bf105ae38e41cb8637104a1eec3e186fd188a31243e78de90b0630fc8d386b118862ec442e92ce86b31c2426f427b927222e48998c4e826316a49a8893d126e01ec8668135033e015430c8131102a1bbc41e85850fb21fb49a087ff0f9e1ce2098c5a926a224e445c9133219a30ec1e881310b524d4449c88b92266300a098c3a7073d01ee02a8c5f0b5201540348131127a24dc49d8939211e04d40cf827b06b2314c1d58c3d00f6315a1d5c05500d216a4098893b10be17d409a819f1272423c49e893704f60d6462988b9084e186441e88110bda20142ec889b0f9e16d40c283970756209416b86fd15d630f4628930f02461ac40b4936717650d661e8835917e60e7e13389d10c590d661d38bf284f716a430c8aeb056a4c9413d86ef0b0a1f643f687cf25b21ffa13dc27b18590c861cf832086931eec90692d8826b0154536813514ba186438483590fe61bbc52d4135826a297213dd10518c104c69a8861f0be633da087c369018324e4847934480d30d240cf80c1026201a402a827b02121fcc2d486190dde20f4087816907621c244c4410f8bd2181c2d483fd26a22c1c4ff835120be337c0878ce908124d84668410f8bd20f7c3f9909705c6353438787131756043c0fa919125bd0ff649e889b0a8e2ba213dc349033e04c403480c100aa0f7c3f986070c321bbc41e85e90bda06141cb83ab07fa214c420874f04f61c2439f8af684f7204c40885e90fe616a413d893b26a2417c500840f19bd09ee30385ed030a0e5c40988110bd220143f9885f13aa103c62285f104f6108426c86f90e2a20944ff8baa881f181c3e7858726fa194c21e923e87fb14b49aa43a3894a02ba1a4c06906921c245364349818204c402a83490c32214c7048a5a869303040c3861900aa06bc0988349022b04540ab83df086220f21a4c1870c3201540d780c102621fcc30386ef107a46d42f4881106924d543c584d9084209ec62285b70f9d0d2630c883d0bda272213dc9231899043e3a391b507be1c3c3c6810e84e31fcc2b2843d0b0e4df45d5410f821e2eaa0c5c5f5104905f61a786ac826b04d4537413180d204c40cf8135033e29ba09ac5a90fba0ee46a58a6c826301a402a8619030e06bc098813503162be4138893d113624dc49c88b9211e062c303812306a205f43db8547021209ec1a48ce119d61f0c68e427b86a218b46498d1d240630a2138c5a926a2417c138417d8246062c49c893b211e1edc13d817d0a52334a13dc93d1136151c0848939117224ec0c586070c5a305c294849b1931062e2d489550fba0ee46a582711662417c0c591ef127104d613d8af904f604c403486070b520d441d193510c46350428284091a62145409a43a380d209ec0988607127a226c2a38109132a226c2a3810906a216a4634934b192509ee09881870c3201540d780690b5225543ee83b91a962cc40c58833134a259c31193870a0a04d428a8b1c83171c8c39583f7163904c603485a902624d4482f818b04e32c944aa8d34831716a40989351030e186402a81af00d2181c0c583491132119459a8cef06a2151c224810918520e5c23c418b8b5204c43119351030e186402a81af212e14b403480c10c0e05c40c58a07166a15bc09183511a62140409a8433132a47449778411038e37d44c385dd0fb209ea0c5c607030e186402a81af02e216a4098861f0b86188c9a8909700d225541dc83fd228614044d0813511360e8a098c131127a226c49c88b91276061c30c8055035e14b403480c1109a05f424d818b193222e44aa87dd07724b9c41980bd0e461a9458e8501229105f645c8349226609c40be922719c1062e02a860700d2061c30c81af0a5a062c098893d113624e445c893b212e05c4207849b193222e44aa87dd07724b9c4de88330e7645c224dc607226609c40be8547021218b4611440f8c32015442688b900d21f44821920308ca32620bed13304e22c9a098c93d113624e40c3861900aa) (ReplayFast.packedGroup 6 0x302e60585012181302e60784fd18152ff65fe88ee99a3030c44588c09973120461849518d021adc6348950911b1d6434484e1018a1cc447a888c996b24c43984cb18f2e214a656c30f0611040e3fc8c94807b00f4081492381f6248a654c0530d0e08440f24ca7809e078a652c233181132865e38b36985f1a1c6174c9d80864b0a649c045230131f601684b70b9131e635c921500ed31a687d895898b71fe457a4c51896e2a5220ec3b90839313e71e846f204d267e89584428aeb267c451880f0aea1eda622c1330b35172e2d487dd0b9617048e545bf868e16fa26fd20f09bd266e0918351133530fe0b4887e8b93196c2e44c3b82ea20541ed839092231a243708910986f43ec86990910c5e0722618c2490d9d30be0f18da70d6930ae7708ed508de3792614ce4d209211bc8194c238066375260bc0550831305633587168bdb0f8c06d88430bd217b427b85970325050e0a1861e980b1b7450380a10ee5300e1cc8c9497e32d841cc8b4e976300dc5b7c6dd014202e45b2c89704c12cd62a6830a966301846b44b2598ba10645a8414b82962fca58bcae516c12c4e2379252960f48cc7a54b0194d64cec5324af9837606f41604ae58f862d62376c615106e1bb2571cae320c2400c3ab900495c7401c806876320212ade7ea8f2d04023d7a54cd059209529ce80c87f9201d057e11f90d6817f00bc32c846f0aa610bc05f86b882a3057c0a8859a942b056450a4a43806249b442d9052933b08ec4ce4a158082091c0709038940f198c925482d923222e485085771059280e2d58d4a939b142c31043ab8756265a492c5a9227518e631c87c690db203c43648fb8bea16ac8be88fa920f16a449289cc882323dc2088907117215ac8a748c587ba2312500c5a70a1a1dbc4ba8967270d21b61a2886c90f71f741a8887a93ff053407e811e93e7468c42149f186a2380a4f5c417233102a605481c893b7152c2a685e30bca490a4ecca15148601bc54c49d58cde111a4dec6dd24dd268625a846b0859004e009911c933b0a0488140f781ee07ec033859a932b49f4829498b8d1207fc8b54989850a4a4a4c1c27d255d260600d8015011d25f63ad8d6c92e71d646b640dda07201740ca80dc92e3199442a855321d222ca245c48b0da5254e3d582f8927f199c01d9052908f00cc4238074925f02940e880c51116232a491c3131041247e1009052922f230c466891183c6001413048fd8bda064a47dc3450b7d23be1a291ea91c714a48e889950866071c08b91d91be9231609c80db114f05ac0c948a5840608547a848a19c5a11bc80044a7894e13da435c75f0eca413242ec4bd2155071688681c4908f4a9c0d84833a1f244743388494904343ec3d4926d0c620be2405c25d213e43823ffd11f051e42ba3fdc7fb1f761d747da47fb8ec21d7c81d47e189960a3a3edc0510fb300b403a47c18cb62564216890511751ec6123857982ba023a23bc56d0af211da3b6c20724e51bce37982748e771ce446289cc8e7316a431144e7923222e427347298b620d443ff47278086075a387c705133a2582384c03501611c0e10b924a8def018411580948d7b48c435e8e5b007a399235ec03500723bb2356cf131e4a082c78146a98aa631b2352c3e7268641722b4c96d12ea24644b386210c4617042b484e28c8315242aa44e981320d82273c4e909ce15dc8a84637927222e44e6893d0fba049c1db92f28027005c00983090c8a07ea2e7c02d0cae12f42e4c46f08590dbe13e836e8b7f0ebc70e418d877222e4847818c8b5b16b41df83b11a0516b666283b919b515ee667872b199115c685c92b086c70d8c1b0456f96de2d92179c59f05e515863f791688ab31de496a401f8376007a2a2c5f50e05098e0da82628a2f17ec966451580aa312a26fc8a71081136e3d084cb0f35126e0b488b9211e203c963447987721cac20e418982560622232c19f14b9043e087805507fb067c535418fa0b60ff20c6c18d031e173c2ba4459833e299221ec7130a4e135a218c171074e2722213c3d922f5107684788b9106220cc2e7857a88230ee447b88fd12e622e44b391f30ae9103e147911f05110ff649c862087ef040487643d586f60cf20a2c807104904d62a7854d0611043e087813500aa2bd43038171028a015440a83e70c3220f461b410f821e09ce02a8c94821f1864087813507ce061c0d7805507ee2bd20a2c14504e60f521fbc0550bea1f6c49c88b9192e323c1dc880710621c8c39583f718f10f562d58345076a4af2087c055021e4b745ff43ab92ce4d42087c055021e2bd21cfc1c71be9043e0c38619026a0f9c0d782e30a5a05c43038055021d05162d5834523a9043e2d5812307ce18644f18c97028a213464a810f0772201c1e8935118f2408449c908f1172063c2708830856b226444d908f127a0ad21acc4a122890cd64b384db056b1f6c2e288fa84f7015462e41f98b56048c1e087e90b924aec2e2891e83131fa448f4135826a01540d28c5c828b325c08acc9515ea045461b413580aa29aa08dc123031d043e3a4811b021d04c62d59350823717a428b912908b2107483e870f09a219bc3ce41158bea16ac2e4410f8c26128428b92fb225103069928aea80f717c4636406986a22be202ac06900f604240608055022a046c2d4810f1a92187a087c10f07f9)) (q (ReplayFast.packedGroup 6 0x86c3958d7f1b0e1e4c5c342578b5a0efc2708d7d01e22a4a119ccc50af60b8c53d41db9af20fa41a0858b0b1a35cc19c836b0622326a0e5c1351ad606ec0e0854b0a92153c0bf8d5d0076072c6a2806103b635c410982331afe448445a888104ae36143fc8c810aa635ec0228d510052026c5ff80b9051a12bc93a425783b605de0e081768467152411c9163176a35ec2a98d8502ef3d54146817683b7072c6a2817f1aba04d46b583410a9208c4075840703b635fc10d87d11afe448c6c241db84620a840dd85e70bca15242c6869522c64a1c14f898919e235ec4ed829d0cda35e40c98d850aa6315c5ac83b91909072e0bf8d5d026a35ac0dd83410a9a152c2a4858d0afe01b410c814102c22b3457781cb1b0a24fc2a988b51af621d40ed8695046619bc329833d00f22b74230870d04ad0cf60e0828d15b9076e6c28c5b1afd072e6a882191eaa36049c888b510ea05fc6ae814111c6355c0e586790c81072e6bd8d51026a35ac0e085e30baa360426c84bd17ee0a7c14641779eaa36046a885e30baa190433c8d7b09b2434209ac2010a92076c45a8875026a19a4333865d1af636146bf91631aa2351401b805300ea01c42308141104e357209ac13502ee0a8c0ed833d062635cc09a854d061e153c186837b1aee0da445981cb088505de0ed8135067a0c4c6b9854d061e153c186837b1aee0da445981cb02ee110e6b883ef073505de10081db02ee35ec01f8d57132a360c1528134867b076c45690fb026a080487081df0d12015c6c182bb1aad0be602085490a9e0a160aa811e82ef22dc49988b510ea220410081c10a92354401b82f902ee0a146a2805300ea118422184af01750a162a6854922c635fc343833d1afa0a1423086b70d721d8c3fc8d810f9a3612142c5e30a921754142433d9aee1524241844322ea132c6c28d8105221b420bbc2f9116e24cc09a82010a9205dc19e8d4522c6120c89b8d7f22ea132c3438d851b021fe435a87570eca360c1528d70867b014c287817f1ab905de6a88037040205dc17cc045009235146ae80530a1d05de6be88b7126622d443a85e30a92175417c8d7f0d0e05dc230828592ee110a0bbc6b70d721d543b487630eba1fe46b88d811b063614339828502ed0be62a4916313aa3514230805300e9076e10081da826b080409a88bb115e076e6b38d50826b35e418a82010a9204d43d488ad03b643fc0f28d7f0c52247c01f80311af6458c6a241db840215240008053123e44846a286691afe458c6bd41359af20c5410090e11af20c541008631026a35cc17c800703bd04d62c583410b1a076c19e8134a0a3104c6c3450f840600c40a092ab123d0e36216838d0a1d412e30384d6a06f0c6c05950278c06135a7f8c68924ca4e143984fef80ae13847eed2651f97230444580c49ecb1e5c29f4f558ce619027a7c34d17713d2e2a4913490cb16ec04688649e8f3d1c74d9029097240c2628c46b18a13d1e7a3903f096e3a9a7a3c4b5097a3a82358c93711361ac2742cb5b1d07305c6444e819d063a1425a8e809e1b19b43e94f07957e106457a4f058d12290a781c46123010e163709277213e09821c1c3850705223602b809d1119100e3f784029c1711bc2174a579802295c37e8a529a3f1e0c9094411877210424b8c03b12e11f0601987c09847327c78149a1807e382a471c02d25051ec633089a08bef03ac3d8441f883e238a012c54f0bed008e012802291db09f44764af980da308a01ec66500791bde02186f6895b010c68f40ad815a12b2138c41b04e107ce57c81f29e070f7c97e4f0187a24c2a2fbc58d1fb9155e2fb85568047008c8ca42638dba098a776c5a7270d3b869c093928ac3205c2b04e5b828201da71fc6070c0a4452705c669230a06c2702c00500064acc8294dff9bfe48145034dff806e12e405a4d019a0237fc78d820b1e6d37fe10281ff1f5d34067b28f4d042e3c2a670c7591fdd27ce4f98ce120d2088410f8e0499c327cc6ff8f4704463d524f9c9f319c208241058e1e99c327cc70582111f1927ce103820f041a3852356cce113e61ab4103820f1e3933866808ce10426086c7a74d019e063c041108f0c93e707fc1028d0084a313f45554089849e094404486ca936f22f40ef496fa0a618a49304835910a21e222fc46108bd17b631f896e89bf0f8c3a880db09be17b441a89f28c8f38fc4db84190c8d38fe4db80550c8d27168288e3f206526de4e28197136d38fe2a98efe9c6b088410d8dec8753169c8b989190751387616c90f09bab17cc94e4da78d5e42526d0c24323b535262da89ba92570ebc6a4460b901a182c24e892a883f106c20f860725910ea649c83a89ad3225c6b74d4982d2236a2d1c3510fba168a6a3c17107c934d61db921a8e4f091439347358bca177c2cd47338e6618bc39a4d33876233aa2ffc5ff0c4d1c2e388870a911b1b644464d298cb211bc01e4d2184ee327268fc2412381347636e90568ad74d442b59130860f0c1c88e4d059be208247824d0384263d42570c345068e2b82405c687101534061008f8c913b107444e4cf18fe64e5242dc85b24ed33be27f86fd100e0514395882d132124ae495920890b7216c928489387c2224a528ca530a0e29422e4c0330b9133867aa82171e8d337e29484d699b701bc8674cd3842e3c1a607c041023d) (q (ReplayFast.packedGroup 6 0xa041418d771b02207405a8d811aa2178c2ea8d7b09b212f463a4125800e35842f385d5024a357401d8d75000e3584021823d0372179c2f1854b0a92153c64e92af215a19ec6bf8d7b1b0a154c3fc8be3041e072c6b5403b800e358489f80071ac200ec09ac5e70baa04961408184816b459486c80778906135a01dc0430a92153c0ac811e800f15242a781351aea01dc00383e91ab9001e0928d57007602d46bf800702ee35ac102868700ae487c35c417780ee03ac09a8d7502ba091c04b840d016a16242bf850f008a123c2f3858d053a064c36881ae800f001c0bb8d84824b001c6c282330382049409a8d75046617942c582a3081a0a9c16c88431096361a092cf550519001e03b800701be049211bc04524e90496003803b016a35fc32e8855116a216403b8125046e35ec01e846901da35f211bc0770bce178c2a5854f008a08dc6b581bb0397018489641258c82001e01d80b51afe197442a88ad21f601dc09a8d75000e35ec0e58d6b046e091c0924237816a35fc03b8045116e24cc11981c10a9235c411b844708c2120c08987691af908de33a828c824b02d46bf8687040a04949308d56824b01dc0228135024a35d20e5c077008a04d46ba823500c215e2089c65d040a1a1c35b4007807602d46bf865d10aa22d442c88b3112a22b487d8077026a35d42a6854f0aa600f4230811303fa08d46b58111000e03ec87f8cad1ae502d603b81351aea152412691631af600fc33480b50396357419c8d850aa6215445a885921be00f42308113812e04fc08941cb80ee152409a84071ae904960ae9038816b01dc2a491631af6070409a8d75046601dc2218d5d1aa200fc07680eb01be35f41468d57096e3d5404e8d85016a42f41d040778bc616242ea857f1a8a08dc03b8d7d0a260494335866f1b0213446bd8491096a11ac54a4125846e351409282031ad61a540dd81cb1ae208cc20082d50a2110063c4877d13b5049628980771afa35142008d5700a216242f184f1039635c409a8d75046e092409280310d72290452288b50a024bda289c23303960b5c6b844019a8a072c6b8829f1ad6080c018840080ef072c6b88d45006201dc14f8d6b0406100203bc1cb1ae204d46ba840d1a8a355c0288237039635c43ca81351aea092409280310bc616242ea85130a221ae445a88750a8235ec03b84610a7e14f427b868f09d604b203bc0310bce178c2c4858d00ee268409f84af035e14ec0c982a509ed15063ca85e30b1212043378cb90a7a1a3c27b4513839603c46b845119a8a080c6b581cb1ae204942f2858b25ae21446c34237846e35fa200c6b9115a43ec33c4237826a35d46a28031039635c410e86b9116a21d411b8d7d115a43ec09282330382144435a8291080232c46c3451180ea014433c8d56846f11c403a805100a6355c14f8d6a8397351401882150d7222bc46882371afa072c6c1833d8ec20b3a0e5cd45046e35f401882150d7222dc49988b510ea072c6bf865d0ed211c435b92850d0e355c15c8d6a8397351411b8d7d0062085435c88b510ea1524347833d039606ec00c8d6b00a601d4230846b13aa35ea19ec2c70466070414642379a8a00c410a86b9115e234445a8875115a43ec163851308c20cf46bf85110a82355c02880710afa08dc6b5457d827e04d46ba81df05960c3c49a45419a8a0b1c289833d1afe14443bd8461024a13b4073853c8a2335141638513067a35fc23085111b05144e6a28031042a1ae445a8875058e08cc09a8d7503824a146ab828d00ea014c6b585131afe19ac3c387068a2735c46a882b91b061d7c912433d8466070435a828c824b0cf46a28d710da2049211bc77b026a35d411b86d28a2300c410a86b9115e234445690fb026a35d49bb8d6b046e1a542758d810eb60b3a275c66b0f0e1b3a092c031042a1ae445b8933116a248443a8881115a43ec30c8d430bc615042a485d50afe35f431381251afe13ac230846b1af619bc22084af09ae35443c29315016a19fc34a800503c635aa275c1351aea00c410a86b9115e234445a8875250a01d46ab80531ad608dc34a82b92536360c6c08759059d049610a80310cba1da423892850d6e1aec288807500f2144c34086850d0616c424e81250afa246c275433d9a8a00c409a8d75067a18c40fe8249045e1ae46bf8d6b116a014c43a86d11afa11c43ec8d508da318946c346b58a9211842378d7b09964cc219ec0310eaa0cf46c086630d6a35fc10e86b9116e24cc6c387810f2e360c6be868124d51ad62ea857f0f261e5431346318c82361c3128d45006218c435a86b9a0a6199c32e8d85067235fa35acd7d0bc6162445688b521f621d433c8d5709e201445208a470a0601d233cc2a7053e360c93b8d6a8c830b5c11946319a8a16242bf821d040635fc6b586d30d2a4dac248450f8a96153c0dd80610052179c2f1808f01c202ba221c549080f153c1f4c159181d0dee23787c0867b17542bf878d23890ce62a685491e190c462f385d503090c366348d6a8467152411987d11b09095e2a98d5c846730042a48bff0f862fe20e5c54d0a9619ac8cd4135826a35c40e58d7707de07041449182826b41440e58d77026a35ac14e8d7907d2179c2f283910b1a0a7c0c98d570b12178c15084f71b06162c96b854d0a9e076c18681e90466095c59d8b811716) (ReplayFast.packedGroup 6 0x125a232c65d043a414a22cc053040601d2225c211005a4c4a221c66f210a1b2a206c6030c350cc6198859a880f19c411f86ce8803191c225875287f716743538b23163e167c2d28b2a87d3204440988f10f890ce67fc83391f910f563b18fec86e706ec0de82be86730dcc7bc4327802e024a189c6351c362d3a186c5b30d4d0be615c8f5e85ab011c0eb428d8272033c0c942878a9e2cd2142d10f059d09361268dbe84af0d445708ade849b37143fc8da884671d6c36c84bd0e0907962f185490baa459486c848109ad076e105925683a7015c0d990fb05ea18cc93041cb84164cbc92b41c1903a372a0d5cc3710f1050634490e0826b1b84934875f0d02233447a872e8077015c0614025a21249a2003c0071ac204d439380071ac204d402185e30a9217540a08d7b1aa206ac6c28025088609046ae911f0aa6360426c84bd18d9009601d80071ac206ac6c28d7f1aea1fe40128d71044235440a08d7b0bc6175433b8d8109b212f45ec81cf183d00ee0038d61007604d40d58d851afe35d43fc8d51028235ec02185e30baa43941438d8109b212f463941ab8a9a15248f84177808609042bc41418a92001c6b090d9026a120c8b2803b0bc6175426b828720f104d60038d61007604d46ba81410ce20ce412181251b0a435c87c91db005635441438d7b1aba360425e83a102c3242c44180ba8283001c6b0803b1a8a00946b88d7f044635440a082871b02195c3b281611af611bc2e784bd10b225844ab92410d6d05860038d610bc615242ea916521b2135c293852914d105066bf80071ac235142c4857f20f235ec24a846f02c23d548d98d85028235720b0cd7b1aa2178c2ea8d8109b24a920a0cd45000e358409a8d7520f235ec23780251ae2088c2a485531a522f444818229061904d609a8d7f1a8a001c6b0803b068205fc6ae81410afe16340b080251ae215242c4817722ca436483c8497050e149c2948d810eca28620bbcd45026a35fc01d834102fe35740a0857f0b1a05842c48d7b092a11bc57641359a8a001c6b0803b068205fc6ae81410afe16340b080251ae2087c6a88135045a354401d80071ac2178c2ea90d721f20a1c6bd84d91b0212f456a41359ad6014c01680251ae2087c1a0803b028201c44378135124635ca09ac54d0a9e162c2c6830b07aa0c2205fd377041225ea01dc5e70bca15342a7803b07220e4c1848327017d02d62a4854f00860a1201dc03b0a9a153c1858d77000e35842a48311008e047c0d0815703b635d201dc0071ac2179c2ea803b061e04d46ba832f1ad602d40238184816b354401280071ac21ffc09282411afe351401680b4826b0d0405f403b80763542092c24303ad00ee01d8d450bce175417c8184807700940038d61007635ac05f82290622011c2079382817f00946b88d77000e35842f385d51aea0fbc0c285490a9e011c08f81a108c900ee0168d770a9a153c1858d7300760c4c6ba80251ae2082403680071ac215242c4857f017e04948b290d920f21f8424b41259afe1a1c0128d710412014c6bd846f00ea4e3443740bf800e35842a48671017e090c19c91db1af62ed412b8d84807700946b88209000e358405a8d7f175e00ec1218d74817f00940038d61037215342a5854922ca436483c90f90d8e1c3414740b5804a35c41048053000e35842a490ff118221d403a846108de43646bd403b804a35c40038d610a92153c1f78bef14b230b40e681ab023e2b9c0a08d5c804b001c6b0854d0a9e02d405f822704760b946b58d7500760c2c0128d730626296201dc03b1a8a001c6b080bf044e35ac029823f1afe02d40fe8d51005a0a0c6c082810bce17942a685490a9e0e4c184830f21fe22ec460890510ea173c03a8d7b08c2436205fc0071ac202d414085e70bca15342a780bf024a0c2c1848327072104960038d61016a0a046bb8d730bca179c1c980bf050636046a885e30baa43e46bd84d9097a3104092836b18a60fec6bc41258baa178c87c84d9073231d205fc0071ac202d41418d81050235dc05f8d85103a2eec0038d61016a0a0c6ba803b1a8a06e410682251ad635fc34a86710542276a05fc0071ac202d414085e70baa4dbc0c240b5800e358405a910b007635140038d61016a47f46ae802f03fa089c11d823f1ad635d46bf80530d0e02fc6bd846f1cb621bc87d81e5061e0c4c8588d72817f001c83c8d60816b00ec0038d611b0a02d405f823b047e35d46bf87f903a635fc6a285890afe35ec24a846f18c902fe00393831ac102d60038d610bce175405a8d75017e35fc338899d030902fe6ae80071ac202d46ba823b215a35ec2a980bf0a92116205fc5890afe00ec35184951a8a35ec23785e30a9217544ec80f11aa235f426984b71a2d02d601d8d451aba00bc0038d610a9216342bf83410282058405a81fd044e08fc6b58d7f00a61a1c32c87f9017e35ec86c846118f102d601d8d450282001c6b081b90bca178c2a485890b1642b46bd855315ae08341128d6b1afe19c414f869505424b5c2008d8309ee2c9c590872b163100ee0038d610bc615242ea823d007635d46a880b51aba049464e92af215a19dc33d8d7f1af613646c08d850ff2154c25e8d24824b001c6b08135016b001c6b080b500ba08f40709236816b001c6b0913f000e358411e812526de36142f185490baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31247fc8af308920d1424d412188e629b409083b11505048654181690a2e26444cc908f11fe418c95887b707e60fd409083411415126e1ef8c3488e711cc1d88a7c88e73fe453e8a1308920d141ef8a70884b289c0d78c530832342c30084251a220eb46d984730936332c1dd906f1955126e8458539201111ce28d8ccb0bf605a43058cfe884b34447fc8ccb2412264484792b122ba0f7c57d41459d0a069c0a24259a02a4cc48004145966a3a140a282590af62b2a19bc3b3144909660a28a2708322a4c1df8cca828b096419b84250d1605146938b331a8233ac95889ef0bf64da20a2cc710832339c24d8991028a3242212ccf31a1e33245c389771a190cde7fc83e5061e096480a83371f3e21ec51382c90b5a28ac5198a35135a26a45148a09143e051440385090b5e07a44c889971ebe22e4489882f106215dc3f187e70ebe1c940a0847311761094496487b90f625ac5538abb150a287428b85a1256125ae530841914da05144c8849b150516b630085b906fa36e442b90190b5a2c0243dc87b19f2333c5888d13164e4ac243dc87b083225ac4c88d11028b17ec0a2496b893629ea43dccf719862c2c4b58cf48b5b25e40bd86a684b309645e68b7884b30cdc7cf8ff90b5a09645c3868b974a2e8c56389ef10f62e8212cca8d04b2106469f42598df2295c624880f02d215d4475837904b20a3a2d6c3e5061e1d6c80b82bb056e0ac47678f5f1ef2015c4de88c9117a077c0f382c90d16289c5498a7b1946284219bcbc1176a0cdc5bc8ff8866f40549008f790e3a18046d982d3176a3fe419b80971c5a16b45618acb944a0ecc51a4ac3962e2b0a2d6c5ad178e4dec1dc806f159516b658b8b11077e2c0a19bc51b066e2df451385ad0bf62bbc5cc8b7f06ea182a577caef07662dd22d6d2ad17210cde5c085ad093a15ec19b8bbe8af70ee494643378bf64c644128991066e15ec6674bc197a22de45da8ff896f32de45e08d331a1d2efe5df8d1297a32ed47fc8bcd979a28ac37e8a32979b2e0437e8bbf19312e065c08cf90762335a5bccb87174a0ecc5bc4bc187720efc6644b7d96fa2e241d98ba6977f0efc1dc8ccc976b0f9414b82a505460a741878f79202e3b3c7af928903a12e061dc83bf19852cd60d48e84964f168490449778bf6126c4bb482d905a3002591c2af1ff12c8606888b524c63b3a012d22f0cee3de43a080a1004a405a44bc89724d12c7e20c8b2a905b309437e8c1a8af73324662857b09fe20b258cc2091e1d0f061e08188962f28ec0378a868af715ec662426fa0fa09ba2e3c5030b5e1fa4395844d0b8d2c263938e2c95ff0b245a244e78e56139a1c8c4bd202904de1db8136869f07b410c417d85920d3c844817c84df09bc1c844e38a06113489c911b09c52bbe2fd8cee9487080c5214aed962e2d7a27ac64709e92b9e1f387f6920b06e448245418cae15021a1c3e706852b8632d8e0a95bf02746ff4add81d2347a1cac8150729119601884648a2712f4289428d87ba0a323d8c0330f611c0e32e87028047006c01140dd81c203724a8c21112a115d61df857495830d4455f4347868e0d4456043198632125a565cb0907622b2a16ec1e905ba094a56cc3e305d52b5e4078379249a20c2569c49d15a50fa65d5884285d70fa417548a9876222a256ac5a70c3d2b4e27d91388adf0f942b78ff8959f278447849798a9225e48734a198a0a31aa37dc6470df514762dd851c93b71aec90a8078886b271c26a84d7086a454a0bac17507ae477a4ecc2991ef1275677d8eff0ec23bc24e3c71524b1267665d83af19c523f67fc83ed1fa921063f983e1258120fe429884087b7210441f859911f90e561ed8175072926264138ba890c321849a848f18c8e23c24bdcfc51ea60c5c7e8456d8ada4dd248dc5031235224e429889292ef26440a2493fa60a14ea49ac75d1f31248e3f991a4879f0eec1e7463987660e6431c49218bb217a42694207840e1ab2267c4cf262d139e28284e6923f1c34135828e8e433eb42378e188c73201c43d85f50b561c849a88d4b127224ec3f187e71172217c41881450cbe1b6431c46318c622b4a306c0ad0705171e6eb85c70c19246e2d7806f1b4d24160de8289138d238e28389a2904f38b4796821d201d204e25c8e80828716ac0a1480b9dc241723fbcee115ea3d3c62e47e18bb60e4a3e6c7ad0fed1f160298687242d1f0607387a08f1b160c2c286a08e7b11bc22542198d960afa103c20704324a1c39e8f9303fe3d5a39ec2011a05081e7938f23043e081c6fd92871e1d086610c8e210426386210cc219230d1c1e44588d48da3302c6108c190a0e3032365c6470e791ad610a8fba8ca319443f786b500511ae6180833e8d6b0c043dc461d8b521872342c17107211a0e33886cc8cf320443d6884284ff0e2c13f83908c8338144054635948e142c51f4633808e468431f911c8c632b542118ad68c37186c10c821f1e39186e7c682151e49167632f90f28afb17d428b850b22f115a62b4876a8ad720541ca45119172259c2b543438a222b3c1a1425784ae2b846034343869a0d0c57f457990a641aa2a5c13907ba45ba2a0c7571ad9144e3308039085914462888ad1159e2b62288c511177e0d2c5e64511868a2b3c5e044d98cee0a0c64e84cb09b1143e81b887089b30a0c86c90ad047e) (ReplayFast.packedGroup 6 0x36d46dc814505061b9c74981851e5a028412e88c9215205cc7168097246e16e403086271ebe1234241900f200208140d8417386d2099c7bc8e930142097446490a905063cb42328c15201d05167bc81a3202a252446488cb215242ec440814508c20a44749851321f240020a2c0971c5a05147968663006221520a2d0e31d264004050802d097a02e2034c0db013201a40d4814517e6026406d8069028a07f4300817106d236d46dc822f0dce05cc7bc871f0cea19dc8008f2d23da0d0c45641738c0205c46da8db90dce0f2c0fe81731ff218040b8819b1e5a36d46dc86e705be211429781fd06d21c7c36286730cea470c80c89e5200202b40d885ef115a0e243d48fc90f560bdc1da83b70a2d05ce30081711b6a36e4373836906ae05cc1e5c6770e3d05ce7bc8f2d0e3e19d480081b1115a434c8f1817286af0abc158860d0a42473a117c0db0132066c034814505be3e7c300852f0eaa07f41b4901506ae08bc47e83cb1e5a438c1208229048640047168f5f201e198402988a1185e10645a543cb9d26405416f8f9f0eaa07f49388a0686af40547bc83571e5a438c131d00104c63a4a1abcc051d2508be6da8db90c1a1374117414585be3e7c3aa81fd06d2099c7bc8145059a233c1a1d0d3129a3a4a0a2c26705be3e7c1b4814526e223f47bd8343102e4054388821904520a220a2c1a307a2051211ad0e3200101a606d8099035201a45f982d304ce18041b482350796405211ac2d31f3e3de40fe8357129101a60348f9f046a0c3c1e881e911fa0f3c38e8a5720290f3e7af81fd06d2099c7bd834312d23de440c90150e82305432a81cf201e190479643cb82e236d46dc90e7039e0a22117c2af05623b3c80b875b045d0d0e7bc86f912920a2c46482290486090445e8f5f201e2564716422f85620aa480b8f5f0db23fc20b9cecf04be0aec370901680d3066c0fe81a30c0205c41b48db51b7208bc7fc8173068601a40a24343902a4cda0b9cff90336068c6f1823500d305cc0348fd482e70c3c0b94069853a0ee40348c96853b2b045af423583460512117c2a3054a0a7414b8ecf202e3d7c7bc86e124ca029491d41ef8cde421c0c24175861e07f4027813b03de116c7af806b049608f480787c91e5905161f383610d4a3f5206dce85032e036c7428099028a06540cc8a8b045e348c1e9830f0eaa07f40f48f5f02ea08d423086c9201e1a1c87088c31266044c35b8f2d0cb641e480042358a6e0f2c804417585be4dc4323817504ce25a440b87430d961c2c11a422f95ce0d9c7ea414581b63a1404c819918b20f5c7fc91af18660edc64640db9d0a026406d81971a4605120b9c247047609241178e2d1e5a403c7af865d0d0e290a06dc0991d0a065c24d814502e20f5c06d826702e609fa12cd0d31299034e25c84b704b1026604c819b0132065c06941a19fce3d7a069c09901a606841ee8ff903322a2c64683b3188d0686069809903420d0c53f8a75156a21b450b4343833231620d0c1950131034e0d091b501a508d60e7828a81a702640b581a112121d1c0ca83e32146137c2c285951ff20f6c323819901a631641a1899d05be2bf41b98fd515b24b843cd87a10e2219d429b86f3092a08d415f43cb95462aa427d8a9a872340041c88e92834302640cd81a1028a065c04c41a1834202621a5c509154506860cc81a118b20654462834b0796338c65d886d1a710f2e57e851a86972c145958b2f15fa380a0d0c16b09bd0516557853b2012200c551412184063d7a04cc121013205141a583cf0796069c0d187550af6168460b8a8315724ac409181690892182c2ba88ab069a23ac4d381a08797069c1e543cf834e289c0d381a3141228c451289f114690d2e1a587fd02890ef62b783e507790d2e0a281a703460d2c1e583cf08322a0a1e7c5a10e7e11241a28a7687971064547434b834e289c1a583cb1faa0d441a28b6a8797068c1b0434b8346069c5138ac9068e146a1a1c34321a905160a2819f0eaa2d6c23983f5163e05a460b85770762048c224894b0c160d3445188ab11d6269c8da8d3903432b5c7494145828a2d6a0c4c41917c902660d4809916b611cc0b48c171a720efc4078189079502660d48121013211cc2148419079e32ea04cc1a1158a2e742148b69069602647ea43e587ca32bc7fc460b82d222a22d6cf2d1ace3a4a1decb8b07ca2d9c1de8ff88b43106450d4577982e341c65d83450891146e1b08fd48a2f2e445cd8423171d10961508f5e87973fe41e58cba8243048421281a316b5109609081a3033e051620c8ab08243051409081a9034a28ba0a2c121084a051224dc71d105a4052212c1a9084a106469b442587ce4c3c21284738832338a212c1a51b6605a455184190bf648243058991211e45746958923197504862128121034e2d6a212c425024205140d3849b08e62c145968b290762145c7fc8991211e0f7c4484473990e11cc67283b108923fe41a283df197911ce20c847319c5126e66a8b15076211247fc834507be32ca239c5170b42252a212c121084a069c5c244258242069c1fac4191a0d04860a2842502422d740d78b5507ea2d841d686fd202a26bc51289ab075e288c3f982eb240e19d480c89e516010fd65aa8a3307ea23e442f851714490fd61f98a3106a22822090c41902420fd41d88c4887eb)) (q (ReplayFast.packedGroup 6 0x4024076853e84c7028401c8257024221e480790d301b649a480b42339d2600e47cf80690c323cb411988b511020e04767825709de402212bc25f017508ce0d8870303fa07fc8078f5f0cd630220bace93007202440318f9f00d2405433084bd02ea402412b875504c60b8c071852301763b3c43e8883013a42ec433925306fe08cc38291a90db624e448c92d318d50b8e80a86611f3e00e403486190a6e0b8c76783811106219c1198749202d0b8e021805d237e0914049426382ea4024749806301220a4c0769015097a294a12bc17520123a4c80a84bd0cc2018c7cf8039012201a430c853f01c602ec767887d10f2220c85490d310ce26f41198f79202e095c06d900f0eca3f9c1568f5e81b71a3c06d425790aa3cb20bace93202a12f433080631f3e00e404880690c321d9c07580bb202e21f485d851308d2403c34781750e4e0a4c3a486d082eb307414980db848a426a048c0631f3e3a4c716802d0122036c80481752002438c796821501ce3b3c94f825682eb036c8048e2d00c63e7c7498263202a0b8c3aa87870eea403c0ba901685c73a4c0318f9f1c5a036c13190152012024401680690c3214d426e82e3245e3de405080b110f2434c4429269202e13b476782e580a20312171ce931c5a00b47cf8f2d042a19a4590905285c33a4c0168f9f1e5a085433492290175098e804802d00d2186433084bd017621f443c88832176221443385c90466403c80b877b0a6a13742768ecf00a2027406240db81223a4c716802d00c63e7c034819701b640048718f2d042a095c45a888110ea02ec0588507000a1f6212bcd671e59036e23584b7171a015468d409180c63e7c7498e2d00d2186404880db201214fc3c387750eaa403c80b822302ea40048718f2d046b49c43814175844649347bc802d08de196c93387c512ae3d7c43a87db05563b3a06dcf9f1d26314480090e31e5a08540698755059e4a0446940d384c6142c97c40919d2638b40318f9f00d24054170875501224024069900121c63cb410a92712721034e0348e2d05c200b421084bd0cc22a5405d88a11106403c433877b0466405a048ce93202a12e45288a95052611ac11a40639d26034c06d80630f121e3c117900f2012324c090900080c7036c3aa80d31d2601a430c901505c6402407787950f0614dc80790170db2018c79682e5200201144cf809722b6024417382ed048e05d45f982571fa9018e11e8043012e024c031805d09ee175c2f5815503090b96749885d043607f47ea815d012d0b8e80a84f904be0b940708ecf013a0b8c807879905423d7c090900121c63cb41028ade824311a409042e584be4054172900f152a11a48008045133e025c1738a5285cb097c171c77d247a405c80080390cc203ae05d90c312e5036e0698e9300d21864074900904be036a074c0ef0a7d036e075826281a73a4c06980db202a0b8c0744121896e041632d925281d338b43c790090f12403c2388a95096e4004871882705be28f206dc7551c5a01a430c80db20121e543c1900f202e041426e853705d20bbc0748ecf013a048480090e31311048632b84bd1625041636c900f0d0238b403481052002438c7968827272232d445641058db21a0432b802d097a11bc2e78a05120621644f5893112c2255c39687010d6e1acc3ee85f5044a1ef48f440db8972036c1718a9481b712e43aa802d08e211ac80790010efa438c80b8f2d0db2198c38740d380d21864069900901e214fa069ce93024208bc082900f1c5a01a427c8d1508e20bc428584b701a62a74800860521c619d4843818501b617ac5e980e509e60b948a342f1805a02cc43e90a9217631f480090e308ca3cb2117c0a1013a08ba082ce2d005a01a430c866b0e3632947bc8f5f0142014c17890090a7e14d407484dd1d9e0314082888685e301a4178850b0a0e12dc54e900121c6036c5e982e518210bc6716866b194a3d7c029871b1ef202840da802d00d202cc43e8879217621cc13182f12002438c06d8c3701ca3b3a178ce2d082e11ac21582f5085a01d4039810b0cca036c77b9019050647f2090ce2d1d2601a480a82e1024203c48044121a02a12e4090900f0ec611c468c4121a02a12e401680bb10fa42a485d87b12002438c3378f2d194a198c090924a85c3186429f90090972098e552850d1529097e25c84b7202a324c800425984b221e2117c9d91d9d07be25c84bd2012052e2419000828b0a7c7af40db9c5a3cb441382030cd632947af409985663b3a034c0db034e036c0d18601013205c403481450a5e025c716814b03de3e7c5d48215045d07be0a588450346180429780971c5a05c46da8db9058e0b840f7878f0f121b9c4c690090336403c99884712002097c1e5882684bf18c45ea8b3d17ae266c5e441ef8296068c300852f012e38b43aa817106d240545d4825f1ebe0a7c15082951d9e405c7bc80a50db20994466886703de42b413141ef8eaa3cb441386630f2a07bc3829009096a400212fc203045f3cb49c181848297068c300852f012e38b40b8836905b2099c7cf8f79051e1c440a582151e5a476c0c2414b8eaa0d5487d90d323c6097412f8ecf000a18bc37081e305f2405a0a2c14503520bc40a58f9e828b18041338145243205c46da8db921ce19dc14441738d2a426a0a2c2671ef2068c300817106d2) (ReplayFast.packedGroup 6 0x11491e9009201e01a41b78f7901420bd47cf876907120b3c46988cf03b2434c130862b0c5e1ada034cf2d004a400402c923d201e3a4c0318483201201140348f9f042e1da411a40698cba3a4c01b822f016221f48549053043608147ea8f5f00c217da02cce9300c6019401290010cea0244025836f1ef2028471682e31f3e0e2471f81b9005a106c23080692012120480780b110fa21cc12b80750cb2013c80c8059218d01a60328e2d01220094800804b22ca0b8c7cf83891d26018c2da86751c7e06e4016841b08c201a427c816106ea23544ab900f092e0d5c3b4845710fa1aec863887300b21f64539911f00a63f541148f5e871307f488f43759c5a3a4c1718f9f004a4004048804b005a0194031846100d2058446a835710fa21cc3ec8053223e08b47af43578176142c16742e3804a40040488065050641e2048ce931c5a00b4012900100ca018c2308f2d01223e7c10a82e30b590586016816083df00b409ac38126464a12048ce2d0cea1184749822f1e5a00b4058887d10f242a443990d308ca403c0488ecf053e11647af40918f121c6c7bc8f2d1d261f6c0e8820302690196012900100c61184749901500ca120c91e81ef2012403c3b1809106ae1e8c552808b21f10d5e11e90f88227028436e8ef70e0a00d48624091a01e405480487631d263cb40898f5f01220a4c3d18c1c81230d5c0484113840a044c8d58a0686af00dc32b8adf01d6081409ac425202d019680a80252002106c03184611d2638b401681350372012c33e91651c7e0d5c7cf83751d9e0e248048481201e088c3b286570f8a3d7c03290c71bea02ac1479078871338b47498063004a400480a813506ae0dd4767867d009638fc8b281b9005a106c23084b9017621f4439911d20f207f414787d90156013c6fa90c686af00948008e9300c604d4716846100d218641ab90090902403c32b83751d9e2b7480b875712a23d7c11390f886eb0094800867d00963a4c016806308c20e0443e88730fb607f488e4357804a40047498063026a19f40258e2d005a118425c80bb10fa21cc88e81fd044e1f640298f5e826b38b401684611e5a04d47cf821527220b8e45a8161910221d40588145800a01d209acf2d1c5a00b423080690c3204d48048481201e209c23288b511020e047678add202e1d5c91241359e5a198c716802d097203ac05d901710fa42a482981fd104e19bc3be90f4804b018c0128461028a05847498f9f046640541ab848d201e196c27c8039082e01a430c837f1ef206d405092530be60dd476780e305c6405c3af86e10d0249a409a88c903b242ec84e92670d6610bc3f182210f7e47a21bac65b0142494c25985f3007236cc6db838110fa21e445e90bb21a6076c217826124d2478c7af91a90dc6405c49c82b712520dd47fc437f80860dba1abce93201212dc01c8175017618ac32d8879201e434c4c18343a0ae3de2119c461046505860a2802502c2405417cc67705eb0a0c64e4161804a018c2308e9303de0584804848d201e144c42c89610cc201a430c92530a82027480b8add1d9d0bc604e812082c3144c42c89610cc2494c4b980a1013a026680b80991ef105160128e930072018c23080690c323cb43348161202a05147cf8175201212348078703042e22d445b888112660e049338ecf202e038c171c775242505d601c84b7232602ea0a2ce9300c600940b09015045e3cb4334846100d2186492984b720121e3c246900f24023de40ba901705c60bc4102814485e31b843b981b085c7405c3348e930072097e76781d1119242a442a417595ba0a847678f5f040a30dc45681b082c300e423081ef02c10096749806308c205d47cf8e2d0072009480782230cb6095c43e838101623b3c00280a100ea3de443b82b31266499c80b425784460764439926700ea4a1480b81dd80a60be476740259d26018c0ba84611c5a077412b8233202a00e43c3802484af11841199015007210848048493096e02ec43e88792176434c216862b20ae3de491786c9245508ce01c84bd02c3058428941dd9d263e7c01c8f2d042a06c442388b5000a2f3a0bac06302ea0774119878f18cd08ce141823283bb3a4c01c806308c2405425e85131216220c0ee42338842057c24941dd870202e476780a113b105d67168e930072018c2308f2d0cd205d480a822f0466402411780690c3207748078465115a22d4869888107023b3c56e8299202e49a47bc41dd845e02c443e90a924a2080c0ee8f5e846712dc92941759e5a38b401c84bd0a262684485820311063d7c1c08091853e3b3a031ce9300c63e7c04881752002438c89b8045247a3cb4895900f006e1c0c45a88810702095c767900901c6456a0bac09100c63e7c74981750466097c17142ed813a076c02b8fca84bf010c3aa825f20121e1c3ba900f202e0bb443c888121a623541788ecf00ba0bd417bc0e301250bd60fe82ce85e319dc0e88f79059e09f40fe81d485db1a04021803907023b3c02e80e3012607f41158f5f0162432c167425f8072097c12b887d10f242ec86982ed201e196c234842c85db1dc44c1901705d33de4050926885c708cc3aa81751d2600e404880631f3e3cb413188b5115e2204468825720121e1c8078217059d098e796866900722152119c1751d26024403180690c3208cc9178f7904c6))) (q (q (ReplayFast.packedGroup 6 0x405c01284af0a822584440895b21f606b44ac8f5e835b01a401284af052a3de474980a1005a02e204cd017004a12bc2a0895b21a643ec0348f2d01323de40e88ecf053e3d7c1028910834300dc85a4099804a12bc2a0895f21523cb404c8f5f040a281c74940c7a02a031c58480691d260094257802d034208fc13b90d6818f405401284af1e5a3a4c01b80c703432dbc7bc419d9ad202e2063cf2d004a01a480b9015018e38b47498037049612bc14a8f5f05323b3c04e888d0172402443e80ef091a42a404b8a07156e05644a18ef681c7092c3ca91b6818f3cb4331901700d2038c7bc80c70062198c14f825e81c7198c04c80c79ebe080c42d4099852a01a67cf80e3201206748078769018e01a404c81d3004a12bc74981a11ef2028405b88791102434c46a894d059e07f410582211ebe3f5403092a1056e0ca419c41a18cee010c13e82b303aa3b3c11581a0833b0bd4063cf2d1f3e031c8078025095e0942063cf2d1f3e00940e9809900d206747af81ff095e031c7bc8e93006e02ec43e88792152434c829862b20ad06763b8868f0cd61b940dd823907fe0ae417440c780d23e7c01284af1d2600dc05d887d215222f41598ecf055a3d7c0ff896e80d3405c01284af018e01a404c837f03a5031e7bc86e11d26415c0508233119501a67cf8025095e3cb412b8f2d01c640247cf90170ec20674767806913163d7a034c0e320123e7c796819d1d9e405c3b081d3250e031c03482c304260cbc7ea40c7a02e3e7c76780e3201213843b08025095e0aa47fc8e93013a02dc43c8881110a24c446a80c70e660ee4168419d81c640247cf90170ec20094257819d1ebe07fc7498037050a02ea0ced017004a12bc1558f791d2600dc07a4141a4ca03ae99780b281c70264075867703a6010c0dc80251d26132c80080391f3e12bc0a090170eea1b9406d900f0cb607747bc80a10172494c43e887908c222f48698261129a18bc1b482351ebe082c0ed90e11d9e0c3c07184ed22b6191c29e819d035a0ef415d82ea846b010c0dc806104561a6c04982b70a3210020eec1d301d6050480b80db201e026433b8043004a3a4c265900100723e7c13e82b303aa3b3c115838103963d7a0a0c09901d619dc0e98043004a3a4c2659001007213342638f9f095e36d46dc80f51ef21bac4c1827d201e07543af81fd048208d41c182750136491a07ac0a1112e02e2075c099004a3a4c265900101d621f4854826281d703ac80b8099004a3a4c2659001007212bc1c080b91d9e02840a040eb813200947968e930996400401c8f9f095e098c45688b521f622041c080b91d9e00140508f7905563d7c0ff925c81333e7c01284af202a0bdc80787650cae02648048e9301d6405c07a81dc81d7195c2a080eb12c2000c119c881016d05061598f7881eb405415c8ecf055a03d47bc4099a02a0bdc80786571f3e1d9404c81d3004a12bc74982330282405c17181dd9ebe082c34381dd1ef20acc7f38ece85c7010c030822b012614b45d682ad051d050680a802503a6026417b8e9304663e7c8078765095e1b64340854112b6258443390fb21a624c444088d705c63d7c10581db1222050439782cd1d9e3de41db8b2285c7010c01284af04560b8c767809d016d08ce0e9823302950bde04c82f58e4e074a171c05d05ed036e24680da84af403c128ce93006e2fd438141dd8dba473448b40f58dba42644de4099a02a3e7c7968025095e3a4c14980991ebe03d48078765042e42ac36c86dd202e0ab47bc4099806e3e7c3318025095e07fc9c788ad116a22dc869888110ce347404c40f583a63cb401b8f9f0cc60094257928704722ea41098fd5065e0ca47fc8fc910aa22b445a88b721a6220443380f501330e044be809883b300b404e850f0fb5074e12881d91c5a3e7c01284af03a64024749802d017621f443c88bd10e6434c12b82e3201e088c23887d903de0772171c02503b209447cf8e2d03a63a4c01684af017621f445e887921a6095c1718f7920ae18bc17a8f5f00a6078e10481e285eb1dc434786e50cee06e415c822d07fe0ba683a82b708010b8e128802503b23e7c71681d31d2600b425780bb10fa22f443c90d304ae1dc447642579d2638b47cf901726ee3d7c1749017201209f41558ecf01e60f142708a5483a7009425784cb20023a4c01980bb10fa21e444088bd217621cc86988d50b92403c12b8f5f00a608249bb901703a63de4170d0570c5e078a12bce93099640042578695045a13ac230842d0c56415c9158f7884a307647168f9f202a3a4c0168025095e02ec441886710f221f445e8873110223548698d1d1ef212bc128901703a7221401682b31d9e014404e82ad1ebe08240ef81d300e20b2c061812702ca0d141da84aa84a325f49bb85410cc2197c7af900f20024064116804b238108d67cf88fd082a2fca0ecce2d1f3e00942578f2d006208540ec8e9305c2400405d84cb10fa21e44409009215222f486988d524a218a4315833d202e0d0c15982ad1d9e49847af41d99c5a3e7c7968215006200942579015271e22d444080bb1d250586018927908c9024604b809300c23d7c107809081d3120487140db8ef6036a048c15d1fa901a67cf91d71ef101963a28a9e80c71e5424680e880b3094455240259d26018c23080252002019433a80590906) (ReplayFast.packedGroup 6 0xe540ca89ed1372201c2d59351127222e445889cf20ee26ca16dc1bd037e0b6a267c7f3037606fc1f08139067d12e64ef81a713650b4e1698472896b278c1a889b885170a2c23944ab94d212ac0d38c8689673dec23944ab94d2323c02a819716b912a6086937e874f191c0de91c6856b0e9c23941498b56048c1da8345056a052216bc2d708e5127e159828e889f23140d74361a5ba11ca147c28f08e50a461488472864b18141d286ef02fe09fa18ec5a9099e4d6a17dc8c726a1078e1b08254836706cc0db831c821b0144085802f0a86049c08688631112230402888e1018a0bec4938325089e078a17dc8df11821f943f582fb03c60c721dec3bd07e511ce2398197149d11ce2398b4900aa2ffa239c47317f5126e97488990a8d11ce0d38a4e87830b1c1e0844888b31fec7e090490ed2410219dc1f5067511461fa8faf1f6e1d647dc43f587ea1d8c3ae8fbc87eb0fd47d844498c9a1d843b3904487831d7c3b4903c877f03c43128f6486a7128c26b434b8bea201c1df881e822b325c08a8b5e81a7034c54d834b155d0c0e2e183c084df16c41a9410d821a042c008417993921c4c0ce405b82f241f402d8029071e0c0c137407b8be601ea20cc419145d10ae59b8055149106a60cc8451034a06a4215442f95660154519442b94ce01545104307846a0c1a214cf7d1f9910962148425114a2c62214c4251bf607fc70344259c322294791426d89960a4a0bcc179004209b20c4c1891681103e316840f008e0a2220dcea7103a3aaa20ac6e50ea50c9e00e832688231cd4421440d906a03121ffd02106da3e021fac7571f6509fe2c287ed0d4d09b6136827e87d31524206438983da0ab41f443058bea0e22142c3050509030635280c087cb00b41c043db82764e2a063c22b018d07ce32381f287a7193c32843cf89b245921e5c2031e090c362fe830c81af191c06b43c7903246321dec3b907790efe4c88511132d0ef647b8411211e22e42e285c325890d4e1a9907a875717d443043a18bea0eac24f4389878e4d6a1bdce7f06f63efa1c1cfb51f5a12dc73f437f9c6e376c25e8e4a86f712f47d64375900e171a1accb630832325a1abc56d13210d0e13484a8867b4a8c16140c18182417219ccb3b16e22f0a19bca93050b0a14513433197060efc663431587ba30d2182c3b9066d0be60d382f7833629ac17acc1714410ba648a885f268d0b8e321864510350b6e1ec856a85a30ccc1984285877e29ea13acaed0e51098e018821d08e24aa4232405980b22aba12fc03315c1050632381bd0281095e7378e8d1ba60dec744425180864472125c60713b908e60b58d46846b005c18241338c0e43f2048c13301223d22119c18502d606ba117c48d21b9077e3d6930c8133026478a8e0d043a3e620eec22d091a010c25841d58b320b6a0e9c05f131d04ce04881331e2906b602987d883431764893419d8bb645da0afc53d06b214fa0abc6712231052e0ab811e82830ac4175413384063832089c61718890416099819281d742ec01e40dd88de4a12063c043256d02ee4c3833a816f02740a04003816e000c05d40b9832206ba054d0d31221026604c8df104463ca204cc217042a389a048cd05042a07fc700406988c21112012c0690132024405482f9050638b40af900f004a0844212402580d2026404880a90506057c80782f91c5a00942578e93045e00b41508f5f00a602e4265900908e202cc991807481730094257806901320244054828305f238b40af900f054206747af40a9813201a40488f2d015207f41508f5f040a48b480740a99e5a024404c8069004a12bc0548e2d020a3de47498037034221f4854905303621974800900f049612241ff40a99e5a026403480910eee009425780b91ebe014c0828f791d260684063887d10f2403c45e8873186e19ac34787d91d9e118406e8c311fa902460348025095e4054075900f0cae3a4c0d680a903fa074c7168091201213543b1867d1a42476c0898f788123026403481d31c5a06b402180a903fa009480a80eb201e3a4c25780ef054e0a6c7678f79013a35bc4658881216a00e40a58090815301a404c901501d6403c1508f5f0d0e0a847af82a71d9e0a6c7bc86dd0151074e075900f01723d7c0128e93005a12bc0e98ecf013a02cc43e88bd12b1074e03482a7013106761bd900081d7405404c8069004a1df43478e93035a101c075806901320a6c7bc80a1004a12bc016819c835b00947499015095e3cb40828bb11ef10416034829b013103ae71680db0912135206ec05305463fe418a81de817302641508068813301a401284af202e026405c82f91c5a037480781051ebe0844749822f005a03ac93b4141805a0502082c0dd201e01a404c80b905f20a0c01284af044e42b47499001114208bc08240dd80d2026405c828302bd031e01284af08ca037445a40b99e5a405c0348025095e02e406340dd9102068474940b980d202647969017004a12bc14c8ecf052a3d7c02b8e93045e00dc05c887d10f2221406e90010996402427080c481bb42a49ae40c79d263de411786e116ca068204cd017202a1b640348025095e031c80786810eae15044ad895f21a624c485d8099035a38b411e804303a63de40e892690e623b3c04d84dd01b9074e11e8d2104ee19ec33e901920020e849c18ef6835b)) (q (ReplayFast.packedGroup 6 0xf8409c816b014e4d3c0f485d910220b741384123824604a452d831d075a04740c98139114e210413981950626029c1cc84670df20a7c1fcc2ab051d064e091811d032a04a40c98a5a863b09cc0918129267209cc08e819506264d444a288ff07e60f9c08e81950182308c3fb43138b5616a457a42dda3420612139c12314d907ce1a288d88253047405382671875047630c811c824718640cb811d84e604740918361062601546258a6b187e067c57a412384e6047402a8129024604c449c908f0f6e327c6254129823a0154094411d96be09cc08e80a70e8e0f6464f8427232e2d342c287ed20aa0c743e78ae4823b09cc9ad894511fe24ec42f85f507ce2d3c5f888e70b7e0b745a68ac107e60fe41d68747107a4d6c4a288ff058e16fc5a6893b10be4bac5ac81bf014e288471c811d022e1bec0f9427384e62d8209bc7e9026d0ff62f989cc872f1ffc144438f8352157a1a1c1bd072d035606a834285ff0f449b884d9071e0f1c17f84b487f706fc4c242df87d63ed210cc81705b207a416f82190a26073c14543bd89b2102c25a434f8bb21f8216fc6450c760b7c1a743ab8a8e13521d2ce2d1c9e20747254327a0e60c9c27a43a1839a0a4a055c0ab037a0e9c27b86b8873b014c1ce9376872f1a3c290438d80ae3f721bcc3790ec21d9c8264379a07e1d6c82043778416334a04ac46101290d5e23480390cb612dc1c643499e6611bc6fc432594ca2a1c2118a88860b13b4421415983fa1ab44ae815906b9084e1098e1485fb11a432d8174856b49e482941998c36066410e8f12851b37243af8dc284ff1334836427581ce06ba138c7f3067d0666111861a830713bc21340a7814e0be474282f9014e065c53340a7814e060c52e8183014e065c13d827483070e940d4818304ea029c0cb81988307029c61e8c5d030e16a4053839718be060c1a483a082ff16ac2b84107820e00a2053c2b5014d04a61fe8af4814f05fc64a85f504e209d41cb8c4b0762203461f8af5014e320490687bb07560d5c41140a7901a05a41d885f50b3e417c4958467074224e484788e90ae61edc1bb8379014e04a44a991251add09c60cb817f14d5064e5368a0d11f629620bfc27f032e0ad414685a9072e296c0bf8a6d07421eec5808de9032609c2146c2b5051a0e5c18282fd032a09d492283bc860b0a341cb89551c0609d40cb8a5a85fb0a341cb8e0315d10a361f3835104fe05ac0ca80c1051a283213fc05504e909c62558605032a09c41a88a0c84e328342048a5e8327065c536819714de05fc0cb8605032a05ac17c8397064a0f8c26f874704fe210c402881107f61a9c1d585870b6a1eec0c98567017a29ac2fa8843100a0e5c9a8893b10be209449c8919075628343de87bb10861d5452d89b1136a297c53188fb09ca2b4c28087d714b21b7c530859d0cfe09c20ccc19914b90b763dd920d15d909d60d482f916b62d7c0c1819f1441060e0c183050b520be41cb8c5f16c2326457b835123aa1cfc61c82fd1899060e0c18055157d060e2bb83050af64d6c4a288ff127a436c49b85a905f20e5c1a883f300aa060c0bf81af04ea0c4c5a78467074220f437c87bb15da159c6f48b5305ba102425542dd96a610842f481bf05f235344bf90e316aa2d5c23a806f00da14dc28782dc84eb0be417e86ef0e9609fc13a457b80aa2d8a182c5a905f20e5c41487dd035221342bb8451100e4d444928305127224f44a283b90df222e449b88ff157e0a748ac92e507f21c8c351875f058e1e6c255457780aa2d42228cb6119322bdc4aa8c9488934c8c0d643c188a20f043b284488a470ac408244738d4212d2057c269015d0bce3d282f2819b180c29184a126c603321a1c34308e510d621a8472887b10f4239405b80b611ca0bcc17908e5103e207847284db09b423945759c3a11ca28dc51b08e515be48f84728a27144c239456d92d211ca218c43108e515ae316847283e707cc239455fa3ba11ca00fc01f08e5152e386847285070a0c23941cd839a11ca140c28108e509f613e847284ef09dc239427984f211ca135c26b08e509a6134847285cf0b9c23942d985b211ca2a3c71308e50a4e14984728a871c5423941cf839e11ca144c28908e5150627d894089831304239453d8346214a03dc189168601ec5f5919f178914de5db8bb900aa2cda297c6950d0502a687d80a88a431bc425a44358c8e10d202dc64700b50f2632383c88713191c1c441338c8e04ca05dc6470175044e3238112820b191c082451b8c8e271a28bc6470a950bae32382ea8807191c20145138c8e1c2a288c647141d143e32392e089f7191c6fa44f78c8e261a279c6470d8d0466323811889df191c4c944ed8c8e2eaa275c647218d05b6323816c89b3191c83e44cf8c8e420225cc64720fd12d632386528053191c01440cd8c8e14b4301854901990e7e32381bf0fa2157c1cf43b38bf21bfa133c26708e50e5623086ce85f73e2477785531efd016602c880305f6141455142fb90062a820dfc1a9037e275a16dc17105b506fe25c81bf13a60e544f682fb138205a42a289e885f706fc4e9839513da0ecc25c8195137216ac25a82fb13d112d60ca84b4872b06fc4e984b9072a133c4e04395872a12e2267c4cf032a273c4dc88fb13d106fe25c81bf13820e5602a89e2837f27a425c81bd037e) (q (ReplayFast.packedGroup 6 0x14922aac2ab05663d74808853d84120e72299c2b3202114be39382928a4b491c1678005197e234a290c0a703fa090c114900b1eba11140d6451785723b32222c0a708c211bc2228ffc8a2b029c104850e8a2721c418d80028a1f0aac7ae4501855a3d7227ac1bf0969109e2c58426849b093451f44f38eca0f02272c7630781137e3b483c087c307ac0354023814e008a0ccc19907c10b8602982e0899b225c1f3c0a107cd094612082508983027415a4495892a4124823875b1f750ad601b82b4892b21ac7df87570eca3f0223ac047024911ce7cb89351f39116e8188765205d07fe0ff8f2e88a33e6c805875f202110f67628ebd0aa63ab221cc0a7052507fe7b081ff1f4510d674084b710263f6a213c5890a9a11ca20fc5d70c0e24fa1f0ce1f24aa37ba181c3030ec61d747a043039e721d5c79d418f831e1714181415b85a603340ad427187c209c2205c4ef108500ce01780331cbd01c60168070881308b429743e7805a02c2138c13904e10f3e3c9934c8783033425543bd814e3a4a1bcc0a720290dc6066885286c71e741e084aa869b0b1c149433f828220ea19dc4f704e10cde1bc8fbf1f821d647da431d89ee0cfa18cc005108d0c46333866920590a2e0dc81bd05150a161158d8e8503304c1c0424d947a141c5224239850a4a3c19b41e5847206120c1c3d902e20f1c0c141c189de20ea0a5c63f0f9d040e14d8290816b179c0e9816c80ef029c18840078a9202d48b285890afe001c87c82410096049424b85250baa178c21e824d0cfa06a40dc854d0a921f542f3854f063206bc28b8362800f02d487c8007016a15248b2867d0a9a16242bf81a900ee0f3c11f823d092e149c29282810faa214c01281c11b8d01de053814b020602d42a4916500ee079412a40778bc6175403b414b820602d4025854922ca06e42f3854d0a9e152c2798255011a047c4e441038352152405a91650b1215fc116822b092e149c126867d020615342a487d50631040e2a480b522ca16242bf822d0456125c29284cb049a012c0dc85e70a9e06bc1a685170181001e05380070a9202d433e8554800f001c05a804b0a9245942f3854f02962722003c549016a45942f185890baa15fc18e800703520cec24b8103069a10f4292827710a637046e38dcb1b261fe43b28d3c8677001c2ea8549016a45942f1807682070c742bf80070352162424b828f069a0be46588dc10206372a003c5890afe0c7405a854922ca132c24b80070096153c2ea833b011a0a1c08f856a867743e405a431d816a12042a49165037215342ea90f90d8610d2126c5890afe14a498040078a9202d48b285e70bca093418e84cb04fa151c0038393077a0cec6d28d9d1b2e368c1b8876919d10cee2c4857f016a15248b2831d09960cec1de849721f206a404680c0877b152405a9165037215342a584f321f10cee2a480b522ca0c740dc854d0a36162c2c6833a863b0c741a6435985520a3a1a6c1a90a9202d48b285e30baa135c21e852506990c762a480b522ca06a412685e30baa337c26b843d0a4a214c01283ef1521093605a831d0bce17941268d8d1b12364413e800707260dc4626424d8a9217942f385890afe0f3c13b8daf1b3207940038393049a0dc4676434d90a636aa18ec6f9063a02d416990f8863b06a42ea8549016a45942f18d9309ae10f42928852816b17542f381430a9a15242a785890afe011c08f80b5092a20cc36486710fa606a40cf83198a9214f45808dca85b308ac160428983ee1a82112c2251c6909ee053828881ff153c07f80f8834f18d452240d988b6036427841479fa6083c7ae406b8b06161c0354123976e2cdc5d78bbd220a2ee2066c147024603340d3819718b209ec5a8429d89fa43ba0a3c1a50247033408ec1a914b9033609180cd14da17d408e8a6f028e296c4838a6a828f033453580cd02460a740538055028e288210ccc7b0732310a0a3c2d907ba06fc26082670432051a14ec11d0246033453585a905390c4e0ca8a0c85df16ac5fe8130853b29bc52c8d3514d9051e1ee826713a2103a091c123019a299a08ac0ad12020a2a066c19f028e065c08e80cd15ea2d7c64b82f90772322419a92bb022a043c4d28c7310624bc43918939031a02f42ba4143814e0612066c197019a069c74240cd833e051c0b88197023a06fc2d4805516c62afc14e87dd06262d642a48605019a2d4c299841f0b6a47445aa85f30c3e24f431b8937169a1ca440087bb0d4637a46a485610212045c21c814300da125c18c858f08aa0ef2066c19707ce01540cf829d06262d6455f811d16c61f742d48619028e033449c893d0c6e22e449b86b1169a200459b86a305de2d84426914b0e461f0498840cd837e1ce4471850116aa03345ab4313833e065c02a8abf023a2d8c82f893d126e168c5b04147833e065c08e814706b2051c08e819704e72d8c0b4c055192d051e0cb82f9028e05a45788b5b13ce32220b4c147032e05a455f831316b217c41394313832e26fc4e185510c722d820b4c147032e04740b4854508a10b7655f805515e909ce4838b5e83270d3466d4147832e04a65a782f90a2a311a08ec147032e04a408e8e84828f04745338129823a048e0d1819b1e0e069c0cd8a21034e0f9c0a38a6a823b04740ca812309d20474053906707ce048c08e819506ce) (ReplayFast.packedGroup 6 0x3fdc17c90150352018c714808f0166055c0a38791045a3d749bb8053118221d47478071027e0d1418a81ae828f029c01a8f9b01263f4c1f68ff700c6095405383588127029c0318e29006a3e6c04780b30e46024c121822908a23d749bb90fb06a9024e17c80a7011e055c0d48a3b0682018c71480351f3613e43918a45012606bc506818702d616ac311893b128a217c47f83f3075a0d9418790f7028e3d749bb88bf11e6057c1e1882b0316292a0afc4671495051e053832905563c047b88a388127023c0ab81950855018e0538035051e029c04780b31d1e051c7ae868900c6057c7669261013a22ec18d809282bf055c02e8176828f029c0598043006a3e6c047872302ae08ac25881dd08c2120c80584511ffa196c933893311ae0b3a031c0a71d1e00d403188bb0636051c766809d0125051e05380350166018c87d88cf1f363f4c021808f0e46055c02e82af1fee0fb41668451048a4a62031c0a71f361a247e9808f0eda49947fb82af1d9900d60598277014e02cc7bb8035047a089c71480eb1eb900d605386e11d1e028413088c9119622f444081471c5200d44e580a70402055c1bc81471c521b8474780a104c2233447a86250f2e018c29d900b09ba1a0439b882910a100d6053808f02ae000401a803924ba3bd47fe8f5d09062cc2049c0a7012602ca0a3c0a70dc23a3c0508261119622040758f5d053e0f9476640eb814e023c1c280a11d1d024e0588003007212bc9248ffc811f029c0498ecd01d602cc74782771eee051c80280cd011d051e0e888cb1102027427080b1000224ba047c0a703fa055c07581a50402024c76680b304ee3ddc0e888c9117a010c0dc8723011e013c0308f5d0d12079c187815f045e402c1ae814682bf068c040815e811f029c047816d034648dc20f8184834b029c07580b3034a09dc7bb41a5814e024c7668e291d1e053e0e888cb11020f92075c0a71f3602cc0758e29029e3f4c11081a4829f029c05980eb1c52094405380b301263b347cd80eb1c521c8c0ab8671201611447f38f5d00c205da075c0a701263b347cd8e8f051e02cc028821f044608240168fd320163d743388695055236840538ef503fa024c7668e8f013a02cc0dc87230352099c13584b501d60ca418340eb814e3fdc0ab89b51f8e06dc07d8947110e030c0c382390cf22782049c0a7012638a40758f9b0a2a0a3a075c0a70166024c71481fd01d60a7c7ae820d1fa6053c338815b819a1b320a7c0a7016638a414f8f5d00a608c4747864505320a8c7bb8ff70dc2028413088c9117a079c18783171f8e487409240eb814e024c714900b0422086a049c0b3064e0a7c0538e8f016603ac19381fd02ae09dc7bb80a1200a010c81c805d012616ec2308daf1b6249a446490bb02ba051c80584891ffa00e425b842d0cca404c0a7869302b50c9e0538f9b051e0aac7ae820b034903ae0538e8f02ae07f4059804300ba024c246900b01d63e6c147820b0a1d03ae05380b304ee3ddc050829f014e02cc0fe815704ee3ddc02e80430126120c7fe848d201611840a39269095a2854464901301d63bd2148c15d1fa508c6053868904370a7c7ae42038eba0f02059c0a701c63e6c05981ef853205ce053829081c7029c1a640b3814e3b347958e8f05260a44059817301c638a43ca80a700a200dc04e8157052a3d74101838d24ca1374460887500ea118429c84af016d038e053829301c605ce053829105263cac80581ef040a05ca0f7c0a705220a4c14a80a71e56402c32e8e8f006e07ba100c0a7082640520f7c9951eb902ce05381bd1d9a3a3c04e872302ae401427081ef1c5202cc8058ae306ae3ff402282011fa6086c7f78f5d0462091e1938a40840301140ab8247064e033455540b3814e07bc7148ecd1d1e40142708037013a0a547ae80571fde08040628fd3110e0c6c1e78ffd096e02ca1e7c489079e0de20f7c0a71d9a3a3c04e80a7200a07bc101817283df029c7668fef02e70a547ae415785ae029c14980a71f3605cc7ae81570412082c71481a58e4e402a0abc0a70a663b3402b8f9b02ae404493288bb11820c6c43a888b07821d8480280ed014e38a480285331d9a0334747809d005a1f6c17c80c508c213744e5853482e706941e080a71d1e14cc7668f9b02ae4044066876108a24014116817308c212340f78e28834b029c0ab80cd034a102422841a5814e07f47cd80cd034a05cc8058223044238a47e9815d0ded0696053828f05523fdc0ab8f9b0a66033498181a501da38a4111840920150696053828f02ae40442998ecd019a401427081a519fa099c0cb8cd907622e520abc0a702ae3d74156828e82af029c2978e8f01da38a40168f9b041214cc766828f052614f4066855f250a11840ab82431fa6441c05385548abf21c418d83e48a5f029c29e85330a5e03ca29ec0a7201614f47148f9b0a663b340ed90fb119e082c07690050ed20b3a2aac3ed05623fda29ec0a71f3614cc76681db118221d445d831b04163a3c149802d013a1f6c39e84611ffa272c871453381ce029c06f8e291d1e00b4072828f200a3e6c2998ffd08d61552299c0a701be38a4747802d01ca0a3c7cd853308c2157c808853d0a1d157e05380e5093d14ce05380e5051e14cc05380e5051e0a4c87184af1d1e037c71490051f36143c3b0802d0412))))) (q (q (q (ReplayFast.packedGroup 6 0x29c4e4429f814e0f32149c0a726e10a46053890c851f029c1c7428b814e36b212ec0a709d5093605384b8848f029c4b24239814e39ba119c0a71d1908c60538f5a845f029c7944221814e3fd210fc0a71d11086e0538ff28423029c800420d814e3e52105c0a71eb108060538ffa83cf029c7ff41dd814e401a0ecc0a71f39075e0538e2a83a3029c80641c9814e3a420e1c0a7202d06de0538db4834f029c71141a5814e400a0c8c0a71c4d062e0538f98830f029c78a4185814e3a2a0bbc0a71c4905be0538e0082bf029c7064157814e3b2a0aac0a70725051e053838a825b029c7bc4103814e4022075c0a7201d034e0538f5e818f029c76740c3814e3e7a05cc0a71ff102ce0538684811f23c4047409799420ce2012c0a70049024e0b783a2812311742cd80670d41023e277883e811b1974102868c8103029c191407191ba0e6a032ce4b208e08447b44063814e024202cc3df067500ee053880b21a9000617c81a9014e0004808815700b2061c01d8f9b054a0a9c150829b1fee3b347ae8f7700ae02940618889110e22f424c81c923c618bc0f383af14b900ee02c8195014e018c0fe901500e200ec000901100ca402c2ac80811c52082410a8f5d08123caa040c0a72026055c1178097247a40142308ffd0cca05d47474065814e055c10b822304160192038c0a7000240440ab87810ef23e6c80582230416085c07580659c523d740638f2a80b3029c0319015000240440ab81af00b21e043bc8f9b01d6402a02cc0a7202a213c053803b000240440ab8065200a1d4402c4065814e0004808803b02ae2ab2031c0a700764054000901102ae018c03290050efe14ec0388a3b148a287c51f8a4707fa24e420e8751149901c605381570002404480a803b00ca40140388ecd0efe018c0d7853f08c204fc0468e2900f221c418d83e51d1d0196053815700c606bc01d90150002404427c806501a6069c02c88650ea24de2032c0a702ae018c0d7803b202a000480887810ef2402c040824d0742267c8958ffd14ca0c9423482fd14522a5454d91d3113a019454b4081814e000480890150ef2402c3aa8157035e04fc2308081011e291420c808d13b638a2047c0a708c204fc0ab8d8b011a38a44ed8055145a13f45154081835e14742158a4480c7065403140718efe484a031c0a702ae018c0b580710526031c7ae8043051e3e6c1458e8f030e00048088081048a402c04782b31d99023e04e805719a2076a040d0391302148a038c0a7000240440ab80710372010c11e903913020a940824063814e000480880b3014e055c01d80631dea08cc3028a6522ca3ff42a987d12025018e0538e8f1c5200b4000901100c621f41f280b11d9a02841598f7680c7029c000901102ae38a4747803b202a21cc031878105423d740d68461077e0202031c0a710e6011c0848e291d1e055c506901500024044147806320161de40eb822d1eba06b4230853f0103034c8024063814e21cc45e8e29000240440ab80631476291451f85f30b56187c49e889b11de32a42804063814e1a8c71480012022073c22285210fb6145c12a403b814e00048088157095e018c230808f0c0e3a3c001887d215222f4439803b01723cac04081af0466024c71481d9035a3b3415c8f5c8127029c0ab80c71eba1a1c65380a702ae48dc0bb823d1fa63e6c930876d1d9a06447fb4081814e06e4230813f00f238a40aa8043010213aa01dc0a7095e3a3c0018879110a434c43e88bd011e00048088157012606bc0758f9b054a0a6c01d82a705423fdc7bb8ecd1eba028412e80570d0e0eec0f340eb814e088c11082911c51024e0538e8f02ae061c0ca803b1f360a4c111820b1c52031c7ae403b814e0004808829b054e0a847bb8ecd1eba028401d408f814e000480880932029018e0539015000240440ab806303fa029c303808f025a43e4059c1030525023e05387810efe0a4c87c83aa80c7029c0478f9b0166029c257800120223a3c001887d10f242a405c8f2b054209dc7ae8f77186e018a05cc037224102ce0538001202240540478f9b0f0212bc805868f080e3cac74780a9806e070c001408f814e40540009011011e024e805877910a5023e05382c7011e3b340538001093e4042047c0a7058e12bc00090111d1e0a3c001887d117a076c2804071814e0004081901080c70a9c7664035814e0a3a000c0a700c600040388f5c8003029c05980931c52010c0318e8f006a40140478157000209dc11e8f77207202a443c8003019a068c25781a68003029c7478035200a023c7cd8761059e234c46888bd0636497400080050161024e0538e8f006a401404780b3005a024c7ae80b91f361d841ce852508c211ac25790e31ff902e605380b304ee03ac7bb4093814e018c038c071053e3e6a038c0a700c60b1c1fc4063814e3a3c01a9005011e02cc39181571d9a0274270838d1eba018c7148051125e3ddc13b8f9b0ec20b3c38382e480c706e4021822b048d00d605380631c523a3c0168035051e3e6c0498fd3011e06a40ab807114760fb47fb82a9055e3d747669377265e0e02038c1a902ae297405380931fa606a40318e29006a3e6c04780b30e460fb417c8ff7028e11441168f5d26ee014c45d88c1063621d474780a702ae0f940388ecd027e02e20a3c0a7006a3e6c0498fd307da) (ReplayFast.packedGroup 6 0xea076c0ed007503be077803a810b021401d40d181a200ea067c0cf007501f603e803a8197032c01d40c9819200ea06fc0df00750386070803a832f065c01d40078bc6001a05ac5e101690e2e1db840e82770ed41c5405f8276017a170c20905c1086610c842c85b7106c1de418385b6060a14ec5f3053900ce2ea83f2805b00b401943118cba0c42230c4610b7911062308440888f1184223449788c21b4a1c9c4970725123e2478392892312441c9443b88760e4a240c481072510ce2198392886f10dc1c944938a520e4a244c51f072512162428392810f021c1c9447f88fe0e4a23ec47d072511ee23d8392890f1b241c9408b81160e4a238c6c3072511ae35f839288cf12241c94457890e0e4a03fc07f072511562da839288a7115c1c9444f88aa0e4a055c7ef01550e260dd8388817b0ed417780bd10fd049e09885ab024e0d1444f419f833e00ea0dbcdab1b260fbc0db43f187e2390212cc3ef1d0e388412c8f7488931624905442f8ece1d647c840f381e600ea196c5e102850cae196832a87e7178c1dc84d0854b124c1c983f3085e0a94709442f88d211c470843f389260e4c7d78e1508d63ea21f8d03b08de40a2180d04704d7392c2379030817709ac13d40438fde010c010830104a202ea1f1ce691ca2076c73043dd83122cfc02a8bd887af0f042858a1886ef16ec1c941ff83fe0ddc5834225879a1162109ce470d6a3cfa0ccc199044a186c1098df6800f162400392ca82ab05c40aa43d39c8611ac81543bb87322eea1d7c3af0776103a1dbcb4507322ce21d2c3f306b20f4c0bf812e8317062c000438985520e221d1c46f1c650d466f38ed708de3b8a19ac49507810c4e12e83a109f50bde7748ea91ed64984997800285eb13a412a42a59f4e11bc7d7427188b212aa07ac02d000621f443982711e8a03d47b54271841206b2069c4490005031e08180d3018e030c07587691fcd09be5a28abd05de103a123c369234103c6078803a83b30e4c298803a811f17b41e3863d011d039e073803a8367149c1c94195906e0f1a0c5c19503b21d940e8415f82be06cc0c5420d887219cc0b1420b82ba0d9a102c78b078d079e34382052441075e2778338836711bc10641958eb61d5c0c5416f83ae079c23781d082d705bc105846f0461058e21c914104f5052e1cc84668107020c1c9411d868a0ed42d2860f11b6417c1c5833505de05240b3893911ca423c0d984a8817b058c0848142807729ac17a811d0336299c0a5816b05b629b401d8195141a0bbc0848619048e02f4532424794da0654506803b235a29aa0b5c195141a00ec5368131127a24dc177810911f603345408a6b235a4194994826f14c9052e1898a6f14da00ec1db87e91406066c533403b8076296205ec16b0c2e20541528f4b0dea12342c2814b09dd00ee01d816b21ee02f40cd8195089e283453383c114de139c531403b82d643dc0cd8247023a29ac24c8811074600ec0f4827123420a841d2426f8f7637a41c941af88a60e4a0bec0cd071900ee17b803b02fa1eec0d7920d14ca1f0c217403b833600ec09cc0cd0a0100ee066819504de04e420f803a827305ac09c849b21ee1fcc24f426f832a28341f183d7023a0d441ee83e314f204740ca84b9075a283406684ab05920fc4137417d823a28dc0be83c08a030f1c012435186a228e47018a4c89fb16e41c944e78a0a139c49c912e854f0acc153827a89d719a415a44358a8e0f321a0c5cd0b82253c831425984b20f9a0d4c435068100ee0d4803a811f06a4047437183520dc20f2c1a903c913860d48b24889f06a422744b98352202a0acc1a902b109d60d48274896306a42bc40978352025a060c1a901810cc60d48330893f06a471d449b8352224a24cc1a9107912360d486ee890706a493d447383522d1a1afc1a906bd11460d48bca835f06a40d744458352314a216c1a918a910ae0d48cfa883f06a4429441983523422209c1a91765103e0d48b3a880f06a4587440583522c321fcc1a915a10fce0d48c3c86cf06a41b343ed8352317a1e9c1a915d50f3e0d48c5c879b06a442543c7835221421e1c1a91709078e0d48b88825f06a45a840678352318202fc1a900be019c09781e2877f1f441e9429f853e410a1dcc549000e43621d2c3c114ce29b4530857d14b50e8e99c8a6c874309a401a417789260e4a005c1771c5e0dac005439d806a09ec1cdc6770e2d07ce0f9912e872731941c98055263a318a1c9c39316a50e5e1d8817e8727065c52f439185a610e21c7c3b909350b7e16f9020871b06a44298024871704ac2d5834525690a2622e8288870b151c21c41fb865210140fd437984d209ea1aec1a9032a05ac87b835c86cb05ac082410782da041a126c17104990d660d48c58860f099c1834357835230b21aac1a906b905a61dc8c8d077205a21a7cfa31c1e11bc7d04015837e006c00a91fb04b90d362f5814286833f647f084bd1d010ce60668848814f029c239424b814e092a193c0a70721079605381e48307029c0c14257814e095a192c0a707410c8e05383a485ff029c17f4115814e045218bc0a7069d0c56053890480b7029c02d4179814e05e2183c0a7081d09b6053826c85fb029c1e34099814e0262099c0a702650b96053897a859f029c2b742cd814e0e5a152c0a718750a8e0538e388543)) (q (ReplayFast.packedGroup 6 0x12c33e8e3f22ca01a40cf90f90772033400e808301ae09d402180c881071d041be82c1058607ac0f4816d06120a3c873405f8cfa012c03491651c7e43e41dc848710ae439c0bd91888067006c025867d1c7e00548b283b9019a00ca021c453010607ac19040338c220df4873817b0619006e87c82d3006a06e4025867d1c7e00548b2801d041e43e41698035003606e4025867d1c7e00548b2801d00d2067c07980e908f609a401483db03d60bd200ec01d022e097200dc01522ca19f402580691c7e43e40dc823d01060c4a00ad0f9002a01f400d82a10bd6033400a801d0cfa012c87c81b90086024c825803b05f20b4c08d844700660f842b2403380be107c01a82a3067e0b3c25580270ea600ca049c283099603ca02fc1eb03a9010e065801480370054066867d009638fc87c817b05f20b4c03e821b037243e4169807d003a012c08d819f21d610cc2ae84af0cfa0ee426584c501ce164c03e82d3003617bc02186450cfe11740f8859b07b6017c1698035095607f40928343083e030417b8fed0eb63e4a021c4ab037213b484183c7006737f424a401b837216642c8859503aa0f6c1c384ce802b012c33e8e3f0372097400a844709f600cc00d827d012500ce0dc804b0cfa38fc12e8015088e13ec26590f905a60e8200ac03b009619f471f81b904ba06cc25790f9002a0a0c13e854b0066010c2c086110c2a163c30983c7072635546ca8d4f045a423407a4043809619f471f81b904ba10cc4ff819f02da06cc00a8283006603cc13e83f7077203e417c8043083e12ac012814705761162021d0f9077206e423884430f66146a019c08b21f10056025867d1c7e06e412e8433036612ac0cf811f002a43e401981a101f608f4122822b0086048a07dc4ab03c208fc092803501e60efc15980c101f5078616982988367067c21983f70cfa012c71f90f903720b9c17c85470366121c01a87a306c600cc0d086f103ae07843dc40338066135c25184f4844f0c5c094421b819603ca082c1051fc9083e06583a683bb13bc1e641a78dae09820d2c24d025105560d3846f0435051e0aa8146833b029c0d2875f03b905560aa8428829b04a4143814c82ab0db41b58f72829b366c1b58dba824713a40608fde822711c4230869280e30c3c82181031b7a0b4419590211f9e0dac3d5807105a60b7a082c50d1fd21abc3b486ab17ca0b4c7c940bd8a1a140c0cb8b93085634bc695838f163502468218f671c8241041e58f3c8067009c26a812301221a3c05e81bf08e20334255863b006608fc12181cd01f6111c906819d2096030415085dd094a157427b86928123048c05e81cd00660334255863b0c0e06740d084d705421774252810501221a6c34b8699022615741bb844707ee115c0a682950069053613b823b02aa3fac09480c105220f547f44113837e166c08984f7029a47fc169805e8123048c05e8033039a181c0ce84d70bba041425282a1019a18ec0df8363044e08f43c6832d0bfe0244223920d041d041630384d7094a17740ce82a1017a073401980cd0c7606fc20f83cd020a1fc41c88363044e02421c8c0cd0e9e0f3214cc03506c60a5615980f2841f12ac34b87f5083e13a40608fed19c23f92091c3910179041627e85b3088d02f606684d521f205cc05e819d037e412c15085e30bba1294024829705320a6c14a8267020a0fec3c680910fea1fc41af91f9079a3f5c8118f630bfe083c09143fb8092125c2428693086627fa048c0490c761a84048844f004313ec223401b89aa006c01084a5204e0fea05ec0bd09a903ee7c7842f1fc63e2a017c02f01f60444410888e86ef0ddc2db8446885b1a3c6fe43d987b204a21e4c36102510e261338128815f153c2f185e7015e00a21a6c7870d2a0e52064c0c900510d0672487631c890cb622783928653019c395842c86430e4c0bb825308aa4592177c68f07290ba63b383c083f74ccc09441d383a60252009c329002618fc31d81fa828f051c094417987e605e2037c06f07810a060d7841b0921064e395916082cb174c19641498bae0d32094c197025101be0378eed0a1a1abc49e90db113611dc0c9413b89421222098c4ef0711024e0648092824f0b241e0411d839a4a2a08dc3b7079203ca086c6fd078102f687c843880db05240cb810d00da181c05e8b4e821b0524626406d829231340cb81490b5618241a2813105de049c49c908f00da27dc4fa8b73076a04ec43f80bd0236059c302810d18d901b625582d70dfa142c098893d126e049c036819702920a0408e80d101e6106c99481650c0a02f45bd4165826224ec48a85f50b56059421182e9097e0d045f84165826224ec48a85f50b5627f45bb81650682130a08ec131127624542fa81970b562dd44fc8341017a0474261860502c90a0625586fd026224ec48a8321053905960988939211e049c177802f13f62ddc1da887f023605940b3805105010c8621084170956065c0a4849309320c848d68b7689332dec08e8cdc892704c449e893705de04243028563017a11549948b7a829323ec2558493029204ec1cb806d058e13e428280f301a231ea249c8fb032e2d821e5c667079512260d784f08077124c01d441b891200ea043c0870075022e045803a80ff01fc01d42d785ae00ea1f9c52d00750ef6295803a876f146401d40e581ca) (ReplayFast.packedGroup 6 0x8a00bc04309a9002e025800b005e12ac00b83370042071a017c5470f3d005e017804b09560cdc2a18017002a09f402f92910435017e0058047033e0c5427d82cd07ee27fc02f401784f6099c025801b002e032c079807f00fa125a00bc2f9009612ac19b8543062a00bc00c89210382181c26984a10bc604a437c800b033e065c27d8069002e01040128147084a00cc064824f00e2017c12d8963061e024410c85051912322c63f8c8d22fe0eca038c1090b0e165c09e8491017a0e7c0384069862a0be4025800b09f612ac19b8543005e006430384d30bc6020c00d819f032e00a44ff810100be01a4349869506ce14dc7f5820680d3150c366405f8c0e134c2f1892105f2012c25580830016006c0cf8315073e017c32287b91bfa16142ca808b0921017e08984b48017002c125405d808e0b6488f403386d200ca025c2f900320eac20f403397e204ba010c019009203342648675062a181c00a837904f60a9c158826705f205ec01985e50bbe0654175811702760364010403385f2033420f817b00861b94066801504f619d418a84ab054e0ac425982eb055a03cc019908d07d2458a019c0c7029a03e46ca8dc30ed236f2017c6070a960d4a00fc12905261364059401d88560d941d88b9280330b5c005c093002a002c00c801d008a06744ae401d8126006400581fd0236005405d801d0c8a00bc34f869d03ea00cc025801f033205441aa401f802a002c00c801d017600bc0fa804b03ee07f4049811b003e115c1bb8094809707f41af831e803f024c00c811b001607f400e8645002a02ec01781f500661a740fb869f0c92166c13d801f01fa03fa019c0150a9e007c13d402f8c9207f4049811b002a357c4ae86ad0f1a109c01786a102ba074c227402f8c92046c3fa802f03460d52017c1d7003500760498019001607f408d8015017600746af895d0d5a00bc019835506ee054c02581bf084d012e2cd847f25a201a406883c48067005400c800b003a2574049811b017613d42a6827b00660b1402e80aa8067005400c800b0d5a25746af809306c6046c1ef8123222a01a422a847f05a100be08d835f06661fbc1b984b4803b00540498019019a12ac08d80bb0376068408f82248033002c0fe80930236056c00c8093023600bc034923d05f2002c0fe80150c920072017c00b03fa00540178385092d00be00a800b03fa024c08d802f070a1b32017c467062a005417c800b03fa024c08d801d8d2a11ac21281d1011d006617c800b03fa024c08d8015003201140ce843903a210943c2808e80371e84138400b824a006c15f809300160dcc00a80bb023609a400e802f09de047c205828909f60a8a00ec01b0126002c08d8373002a02ec00e82a3081600be02f809302460d8a00ec1250036024c0058363058a00742b6812923ea151c01984aa803b005406f82528017005405d80930236049400d82bf06e60b142b68269003a032c044800b009213ec08c83a7088e27fc2a78101090a11f4208831d0b3647e427480c11b3d002e00a80bb0126046c092801b057e0dcc162856d04d20074065808901a210e437c82a310860be406f80ff00ee191402584710d8212ac1e38025001647e48128fa50ec24082005c09313aa005c00e8125003615b4094811b002a0c3c185800b087e1f4410c85030121002e2208e850aa20f5c0058f67005e3f3a025c2f90842025c03d843708d6012c1ee81890a1612aa03dc2f9092e05e402583dd0a0e062203bc0930236006c1b98125058a032c07f80df05f2005405d82bf0ada09a400e80890546210c03b816501a210e425a80cf020e07540a180150872121421d8437065601ec08e86cc83ab024c21087b90f76050c21d843700f60f1c0128e8507ae0bcc139902105be0cc203dc4870f0a025c03d80b9182e0e2a0a1c0cd1bf9041e00b819f05f201dc1518165046a04f43dc859b0ab6118424240ff9c7e0972067c45f08f9022621c85850b32164427786910806488c3e687b30f6a150406780cd020e0be40cf84e9011214da067c04923ea03fc1d340b5819a0df200ec1250036033c162401b824a007400a80bb03a2005413d81bd0126046c02291631c7e111c88a8363084e115c23f85470036184431381dd016a166c4ff814280370d8c022811b003607741e380b50c2a20e407c401d83a20114302801506f2024c08d831504f60074133802902520754034807e83ab005421c85470956024c03e81d50067032401941d5892e10ca0e8c01504f6024c15780f28367033438b4125802a024c0ce812483430aa413d419d808a051e13d82ab01e504960dd80930236005471f827b0556049412e806101e5049600a827b0556024c08d8379037604940f584fb088e04c604580f2824b005413d82ab0872024c1bc81bb01e6067c17c8061012a119c27d82370a8e107c00d4123886a006a08fc4ef0609046e33a866f06c5045e171908281f72ebc5668345082503d634b908281d31b9425340d7837a04c2064c3bb0825029e1378b4081270b5c00a826d087219d402fc0cd02c5012e0c483dd0be6188449d8915053a12fc5ee85cb17c1010e00a84388067067405387690ec2074200dc4db04e1005633e804b002a01a487c801b050600cc02184870902107c255874100be020e6de8d950ec23722021c03300360a0c00a924f0372))) (q (q (ReplayFast.packedGroup 6 0x1bb2056c00b015901c61e0800b00e104ee00586a8826f11e41e0406b8782002c03540b5801602d2034c3c1001601a2099c00b231104a63ef83c0824b24741e041238782002c92d411fa4120f0208ec7250781046e3af83c082331d6c1e04117801606ca089c00b0889043e0058c6c821313fc1e041078a120f02082c50b0781013e02783c081ff1dac1e040fd8d5e0f0207dc6ab078103e60058c6e81eb1dbc1e040eb801631ca06bc00b16a9033e0058f02819b0c4494b40c39f86030c40e8fbe819713f424740c98eaa1052017c369005d031e3aa82ee81831d5493f406d86d21d5403640bd8eaa083205dc75502c502de3aa839c800f1d5400340b38eaa0e6a055c7550811025e0c1812881230bfc094408f82521d54258408985fa04a2041c755080102063aa90e680f71d5460a40778eaa122a038c755038901ae3aa910c80d31d5442b4067891a04a2031ce090251017e40c812880b72054094404f8eaa1d4a025c171025101161e88128807707bc21c4025953203aa010cc03079d00766f08ebd08de3b0200bc6250409002e00b800b0126067c0cb80f101ce03b400e83f309560edc01d83bd09f212bc025827b008a099c0948021004a4074154805a804b00bc0af875f02dd008621c86f90956017c357804f0552094c012802107320e32027c04f069d017e02d82a900b20d3a02dc4390df2094c4ae802500420e640b78191046608c405b815680b338c474b8ed11e5e027410a84ea809f1d7c1d14045801603c402584390df209ec00b8093033e065c076801d07e612ac1db803b077a13e4156825312ba099c1588129008a00941cc80208097005c0058093033e065c07880ed003a0fcc01d83bd09f2012c01a84ab04ce013c158802f0315013e01a8267005e0112025c00b01e2039c1db83f30a9623b4025833d00160fcc1de8501002e067c0cb84f9005e0f4400583f309560ef41db803b009e32346198c8b18ee0dd4578404f801613e41de8197009e0fcc25583b70076268c0878939169a2d5c5b188b9026d013e1ab835900ce063c097402f805e04a2025c00b002e067c0cb83bd09f20d8402c402f80960e92012c02f0d5e009456d404d804600960128b44808f3eb470c846f1f7501160aa8220802f065c303800b01e203b400e83f300760ef425782cf002e10e413d84c70a86099c0228253263e035c8fc404584ce03c40498197062a039c07684ab008a0ab402386af083e084a023c129075a025c1d7811f03ea2eba022c129075a065c18a895d058a025c23983af05d623c40ca854d0bde03240bd816b04ae0134001816d10fa013c4db4017875a002c04980f101ce005c02d82bd04fa02048ed800b01260eb407880e700b60af413e8081008e005c1338633025209a416282cf033e065c18a80ed003a0edc1f9863b0ea60cec1aa89f30089016e00580f100be00d433b805a80bf002c078801d07e60ef413e82ad083e0cd202dc00b01e20b3c1d6831501ce0fcc1db83bd067a107c1754045875e2eba00bc00b01e20b3c1d68197062a039c0e781cd002e07a40f681eb00b647e424184ed015e05b406b827f0069005e00583f3039a073c07882cf075a024c0cf831501ce03b400e83b7077a0b1415e825504d2099c13e8081002e107c27484010fea0c7200ec00b07e600ec16b801d0ce2011411680e700be0eb421682c480bf0074022822d032e0b5c167800b077a0edc1f984f9033e039c02f805980b20e9202fc36104ce423416040598016067c0cb83f3077a13e4094838d00970e640198af702fe322a022c01d0ce20b5c005809307e600ec1ca82ef01ce1a54160827d05aa0202012c17f17cd0086207804508a100760cb82d7062a1a8c00583f309560ef41db803b09f210e413d86f90cd6099c094801d00420d340cf80ed01ce0b141d6802f004a169c0a583a4808b30fc1fc4025875a0e5432281290956009422883c30856101495886d5123500960948399004a140403188390a222ebc5a080fb10d100be0178be708322cb469682c90b5e243a017c9a3140224e4847802325622bfc0f1402395b60b242034021803a0b5c005827b04ce10e433586f90d460fcc25583bd076e00ec010838d083e37f434a824f00464c6c0cf84e8804704a427c821900460e64194856906b1008e6458c9507da1cec64c402181da002a00ec2d7087219ac00583f3085a00ea00bc0470372040483883f7005201ac4dd400b85ae0074125800b002e011c02082a701e5005e303801d09a612842ee85e3049605ec490802305f2002c06680170a861b940cf8315004200bc8468361083e0bac0a0914d057609ec4b1813126de2b3a017c31502ee022c03f8029059a0dbc1838101055a0ac4094802f00b203d418e402f82b20d5407d80c905ca2eba010c607003a134c250824b1242002c06680170a8612bc08484ab05f2067c18a841f00420adc15882bb04f603cc128842d020a00bc05e85030a1a45341ad8d2a805f40ec7b38ea11f023b7c35781ab0005008617c841f0dca12ac0cf84b305d604a484680bd20763a8408183ff0d5e23b40548f3c803b008c17c800b019a005c2a184ab062a065c264801504f6008421882b102520acc15680f30266011406c807f00fa107c24b8141003a340404b9020803b140c286801d03fe2f6a010c021002d008e00b81c70042) (ReplayFast.packedGroup 6 0xd7408980d707320ec405c400f801a003c8278037007e030c13b8f430cce0b6c07292971dcd00fe82782c701c6090c23a90f902663bf4818801d027500de0078037058e00d201bc00f001a030c1248036801f01ec375800f00e100f60bd81810101009e73f8f6f1de23eb4050803d217a1c22007c243049209ea006c00d0cda003c124802702b5003e006866d004e056c12180bc801b00dc16982f9001e01a41b880bd095a0054006400f837e067c274800f004e01a401b804105f20dc405e81df0c9608a41928035007e013c06a82b10639010603483350c4a0dc201fc67b0f5e45342744037833e0d9a006c2a5001a05dc26f82e907a500c63398116803b0c5401a8439002a0dec7a3801d02a63a6c8188671023240cc15980db00523b5c1bf84dd013a02bc1f2401d887200547a3837b006a0c5400e8ea709e604647518ea90ce21a3c0148143083500a634786f10562020a00ec439002a3d1c1bd8039097a007407380ed1dce0dfc1f2805110fa22f44398029208e0c041118074805319c401480ab1ed100a6104925d035a0304826401d897612f421c80151e8e13e4193837b01da0dfc00e86a3048608b47f68f6907de02fc07f897512ce0be43108358803b10e400a8f4701da0dfc25e8035208e0cd418082ad08963da200bce4104fa3e0405083e710fa21e445e90d305c249a47b382b9208100361f88176800b007432e8019042e0014260811b008600340e481850126087c0d888ad21f6076c1568238801b001400c801d042e197402192970e3222b445790fb11a2076c006801705620ab4738401787d60b2a006c2170cba1c6445a8875252e046c74f80931d3200fc07680dd1bb1001600680ed001a0014073809300321a8c1a886250016046c00e821700521d4400b40058032046c00e8217001a024c07380290cba0ab40188dcd1bbe00dc15a800503cd00c632e8465006222d443a80c900ea014c72940298d46379476a8c2b1cb20c640b0400d8032007410b865d0236010c01480410e0600dc45a8875001a032403f8e3c801b006408d82790086003414a8c4e801b006400e811b00821c0c45988950cba085c15a800d006e010c33a80cf02ba01242a8807f02223be2020c04300fe3a7a014c019003a09f43758279008606f40a2804100fa022c04280df01f6085c32e86f91cae3b4c38182b5017a22cc45a809b001a028c76e9117110200a44b880031d5e155c08087c70f563b22020c6eb028a006400e82170cba046c13e82790df2010c06f819705f2067c76d8d5b1cae35647698703056a02f445688b3116a22dc002800d0146027c76e90fb222e2204499897100063abc25d804100ae03ec04a846308da155c03087c70f963aec40487a721fe174409580a680af065c06f8043055a3aec59b8c170119007637581450032046c13e804300ae3cec7338f31055a3c2c00e805b1d6d007606f801c80af03b400ec019023609f400e805701260d2407382ad015902be028840c815b0be400584dd015a11bc6ee8dcf05da37aa056cf091cca0bb475a40578032046c13e804300ad007600c811b04fa010c00e805780fe3cea00ec01904fa09e404980e7003a0ab461380571bba37cc6e78deb00b700e40e5838080af1a8c57c80571ca23ac439e8eb480af4a14437887121f60c6c1c083e2803b046c7998df91d7239ac01c82230269006613e82790086006478d80931e3200746f6846f083602b407380931e3237b423781d9017a3c847318d631aca3acc1f2887d217634a47758057030248d202bcf23030e02d4102805b1072091c78b836b1e21007613c801904fa010c0768f1a8033006413c80431cee00740768dd0803b09e400c80431cee024c73a846f043a211c02880e71ca9006613c86a3015e0074152807f0031007602b8279015e024c04e80c7003a039c75e40c784fa09e4351821d12ba0aac6f0401d813a00143518279015e024c06380e70039031e13c884701ce3782057c279006e010c02b8005013a079c0768ebf05563d3202bc65d2529010e26f8057008609e4375827d015e051473a8f190cba4a5c06f8ebc815f010c13e827909be080c27c807f1cfa3c7c70b8161000a098a03fc2790529010e26f805709ca01fc0218faa80ff09dc14d820309ca13e43518ea502aa197494b92951dca0014070826302b1015e26f84e509f2015c03f814b05663b0c1788e7a80ff1a8c21084f908d205dc02b820309ca038414d8ee505e23a9202bc4690cb6137c101827902ea39f413e827908d2108427c86a3037a0acc13482ad02c6032c0b180bd00d61a8c21084f908d205dc26f8115018e185403f8087015e05b441b813d1e96060435e81651cda398c72a805703cd059621084df096e0bc421e810e82c7137c73f82f11d8d032e3a881af01960ce2090c0a10241051633a81168193051415a40c781920f02026c04d0781008e01183c08183031c1e0400b8782002c060415f83260f02036c06d07810576005844082b30d041e040bd8782002c05e40bb8782002c05d40b7801602dc1e040078016001c1e040b38782002c059415586060f020a9c45b078102ae05583c082a30ff41e04115801604520a6c28d0781023e04783c082970fd41e0414789c60f02041c083078105066ea83c081030f04005808080f7002c03d83c080ef01dc1e0413d8016)) (q (ReplayFast.packedGroup 6 0x1e456a893912320014226809104e50046001803b005611340484005800201e40018ad512722464003819700de018400282c707920224036803b007e00cc03e83df028d00160008197000e000c0308011000a020c3918013011201b4019401387b2023a002c197000e04fc002803b00d20192008c001000e065c00180610fe6004401d808900cd00460018007032e0184041872303f6003e0448026800f001c0cf8042800f067c0cb82dc80070be40014005809a016c024808d00c9000e16b8021009a00740cb819f0022001c375827d000a01ec08b86550cea000c13a80df02ed000e1c48071033e065c00980ed001e01d400182530552016480e40139d3a009479b4007803a09ec33b80070116021c88e4007803a02dc372827b0cee00540088071033e065c010804d002e05dc07382c1000e0b0c1d68019067204e40a68077007a04a4114832f0026000c11381e4803300440cf819700420134017817c802f007413d8011033e065c010804d003209d41b880171d41006600e80b70dca09ec0088071033e065c010804d05820b0c11683ad0046000c01f805300ba0f2403c92bb00fa04940274011833e065c00e806b0df2008402680370126039c00c827b0cee004435180f512da25d484789670052010402d8043010201fc00f83d900ad004600e80370126039c076801904f602dc37280070cee00c401c8d531caa39d46e88e73007a029420b802d00a206d40d38e5d119242ec439801104be042c0394039806e039c01c83711d8d00e600e80370126039c0768019016e027401c887921a6069c1b88f6e807302741f280b100723842018cf6d1d8239e470a814f1f710066375827d003201ec0188ec11cf2033478e40378042013401b401d86e20072017c075005e0f22026c05f00c6016a010c41b0001007600e80208007000c02640238006008a006c259001902460af802080df01bc006406d80da0032046c1f3001902261cb800c810b0b7c006408387520082040c94b001901fe09b800c80fb127401040798be6008203bc3ef001901d61f5800c80e3049c0064069876a0032032c003196d018e084802080c3041c010405f820a008202ec00317bd016e0018d2c80af000c69d4055800634c2029c00317cd013e0018bec8093000c58e404380062cb2020c003173d00fe0018b448077000c5cb403380062db2015c003174d00060008197004f000c5b04025a52e3b62000c2d70002009c0108107087209ec3758005017601ec32a80251e6e3a7426080d11db1009e006800105f200ac068813106e2009c09380031775009e1c18020800300540008149004e0be460b8033001a000c01d812717d100ee0108107006f0dc47da40338042000c006810705f200040a480d9033e0c540e681cf04ba181457b8c8b19060e5c211902906721d4404b402580420034083812701fa3eba000c02105f200040828e828003000413e802501a201740794025800219dc0914001804a00340108001006a0fac1f78033035211d4158836280670084019901a804b009473b402b887219d405d400180560002019d01f097a3a52001c2f900060082015c021030a12f4100402982a20082012c02125c63ec2006c00d004a0082013c0d10911009600183ec804300840cb80d680430be407c805501d5006e1c48045011202da001c0030013065c7424003800600840a8893b10be006a001c003182e0f3c0a889391172008400492390792325a004c0250042000c1e4816900123302012c02100060dc40318169192e00260a8893b122a24e445c81050bf604340a08545031a44c420e834b0b9a059c3f387a7023a12fc261841700721994058887d10f2427444280090189008602a8003832e17ec08280210c3a24ec42f80030066047a001c12f00960084001837107120f2416b827b062a0a2c0db801d016e005433b819f00d6017c04486e9034a00f404883ad1e96192c1a389251de62e6a010c19716bd006e010811e8007000c17c8370801f026405d827b08721954002823302ae1304117400d8c32066c270400385ae000c21c8003001e003405d827b0caa001479f8ea3252e037c771400d801e000c05d827b0caa19d4002902f1e7e084c75180a9252e12dc77180e72075000e007800d0006009433b827d024609447518f832092391c05084cc80070034007800300520054015867704fa02cc09182510dae006c01b803b1f86386473f80270896476c1148f50807713e408d8ea903863e1c72680a107ce088c43e8879032e076443990d300f2099409f836d005d00de390811b185100ae01480150186137c14f802b01da09aa015c2db002a40c401c8029005607f4120822906463da400e80d280570b6c01a8335055a082c0328f690646014c03a801d0a2500a600a828304ee009481882db1f0a0484078829e8007003c00686f9021a009427284f3053e030c049800304ee0b6c014803916de04b440e8f88805340d440e82108007003437c800f004a139414f809309e6030c08682db01de000c191887d215242ec23285c91e69003e006800f0df2043401580c305d2046414f8439012606fc338824308ea1c9c099803500ee043c4e2802901820a02015c00f021a1be40068249006e19c423a90f9223a09dc099802b05b6043c5b782fa806f003c37c810d02e6092401d8389052e) (q (ReplayFast.packedGroup 2 0x1402580010126000c005861301a2006c1e48389067200d413d80b700d61d3407484490582160c2ca828501ee08b409c8229001a011a002c003032e0184004800f000d00060048001000e065c001806100f22b5403789391232001419c810300220224009805d00aa0b4c0fc8085008a0192009c003032e) (ReplayFast.packedGroup 0 0x17c800101e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32318 : (runProg 6 (evenMask 217) (s32318,get4 s32318 0) p32318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3077 u64 64),(R Z7781 u64 64),(R u1 Z3 1)⟩,⟨Z991,(R Z4548 u126 126),Z991,Z991⟩,⟨Z1662,(R (R (R (R Z5441 u22 22) u26 26) u90 90) u126 126),Z1662,Z1662⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6797,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z176,Z3378,Z176,Z176⟩,⟨Z1132,(R Z4855 u8 8),Z1132,Z1132⟩,⟨Z1875,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1875,Z1875⟩,⟨(R u49 Z2576 49),(R Z6994 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3620,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1296,(R Z5000 u126 126),Z1296,Z1296⟩,⟨Z2054,(R Z5772 u126 126),Z2054,Z2054⟩,⟨Z2755,Z7399,Z2755,Z2755⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3854,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1503,Z5270,Z1503,Z1503⟩,⟨(R u107 Z2227 107),Z6434,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2875,(R Z7622 u64 64),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3180 u64 64),(R Z7807 u64 64),(R u65 Z28 65)⟩,⟨Z1007,(R (R (R Z4771 u8 8) u26 26) u90 90),Z1007,Z1007⟩,⟨Z1731,(R Z5489 u22 22),Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6847 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3460,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1181 87),(R Z4876 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1918 109),(R Z5661 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,(R (R Z7026 u64 64) u70 70),Z2626,Z2626⟩⟩,⟨⟨Z512,Z3694,Z512,Z512⟩,⟨Z1383,Z5043,Z1383,Z1383⟩,⟨Z2083,(R Z5816 u126 126),Z2083,Z2083⟩,⟨(R Z2786 u126 126),Z7432,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z3883,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5307 u124 124),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2244 43),Z6545,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2891,Z7660,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3262,(R Z7841 u64 64),(R u65 Z63 65)⟩,⟨Z1029,(R Z4792 u8 8),Z1029,Z1029⟩,⟨Z1778,(R (R Z5600 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R Z6873 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z318,Z3505,Z318,Z318⟩,⟨(R u87 Z1197 87),Z4925,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1965,(R Z5706 u124 124),Z1965,Z1965⟩,⟨Z2661,Z7113,Z2661,Z2661⟩⟩,⟨⟨Z579,Z3762,Z579,Z579⟩,⟨Z1413,Z5203,Z1413,Z1413⟩,⟨Z2102,(R Z5871 u126 126),Z2102,Z2102⟩,⟨Z2819,Z7483,Z2819,Z2819⟩⟩,⟨⟨Z883,(R (R Z4202 u26 26) u90 90),Z883,Z883⟩,⟨Z1591,(R Z5360 u124 124),Z1591,Z1591⟩,⟨(R u45 Z2299 45),(R Z6686 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2957,(R Z7686 u64 64),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3324,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z4830 u8 8) u26 26) u90 90),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1837,(R (R Z5616 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z6932 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z385,Z3572,Z385,Z385⟩,⟨(R u87 Z1236 87),(R (R Z4963 u22 22) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2006,Z5742,Z2006,Z2006⟩,⟨(R u49 Z2694 49),Z7164,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z615,Z3816,Z615,Z615⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R Z5245 u26 26) u90 90) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2202,Z6298,Z2202,Z2202⟩,⟨Z2850,Z7541,Z2850,Z2850⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4455 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1617,Z5402,Z1617,Z1617⟩,⟨(R u109 Z2321 109),Z6736,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3009 43),Z7755,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u45 Z3111 45),(R Z7786 u64 64),(R u1 Z10 1)⟩,⟨Z995,(R Z4734 u8 8),Z995,Z995⟩,⟨Z1666,(R Z5454 u22 22),Z1666,Z1666⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6812,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z183,Z3385,Z183,Z183⟩,⟨(R Z1142 u70 70),(R Z4860 u8 8),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1879,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R Z7002 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z3639,Z459,Z459⟩,⟨(R Z1304 u90 90),Z5011,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2061,(R Z5781 u126 126),Z2061,Z2061⟩,⟨Z2763,Z7404,Z2763,Z2763⟩⟩,⟨⟨(R Z746 u16 16),Z3863,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1510,(R Z5275 u126 126),Z1510,Z1510⟩,⟨(R u107 Z2232 107),Z6450,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2879,(R Z7632 u64 64),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3211,(R Z7822 u64 64),(R u65 Z34 65)⟩,⟨Z1017,(R Z4775 u8 8),Z1017,Z1017⟩,⟨Z1749,(R (R Z5508 u22 22) u126 126),Z1749,Z1749⟩,⟨(R u49 Z2490 49),Z6852,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3465,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1185 87),(R Z4884 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1931 109),Z5666,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2639,(R (R Z7035 u64 64) u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u43 Z525 43),Z3719,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨Z2088,(R Z5837 u126 126),Z2088,Z2088⟩,⟨Z2793,Z7456,Z2793,Z2793⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z3981 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u78 Z1559 78),(R (R (R Z5314 u22 22) u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2248 43),Z6554,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u49 Z2898 49),Z7668,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3311 u124 124) u126 126),(R Z7847 u64 64),(R u65 Z70 65)⟩,⟨Z1033,(R (R Z4796 u8 8) u124 124),Z1033,Z1033⟩,⟨Z1782,(R (R Z5604 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2514 113),Z6878,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3521,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1219,(R Z4934 u124 124),Z1219,Z1219⟩,⟨Z1975,Z5713,Z1975,Z1975⟩,⟨Z2673,Z7122,Z2673,Z2673⟩⟩,⟨⟨(R Z590 u16 16),Z3767,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1422,(R (R (R Z5209 u22 22) u26 26) u90 90),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6006,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2823 87),Z7503,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4319 u22 22) u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1602,Z5373,Z1602,Z1602⟩,⟨(R u45 Z2308 45),(R Z6708 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2971 u26 26),(R Z7704 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3333,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1071 87),(R (R (R Z4834 u8 8) u26 26) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1849,(R (R Z5624 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R Z6941 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z389,Z3589,Z389,Z389⟩,⟨Z1243,(R (R Z4980 u26 26) u90 90),Z1243,Z1243⟩,⟨Z2021,(R Z5748 u126 126),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R Z7171 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3823,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,Z5253,Z1466,Z1466⟩,⟨(R u43 Z2212 43),Z6332,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2859,(R Z7563 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z967 87),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1626,(R (R Z5415 u124 124) u126 126),Z1626,Z1626⟩,⟨(R u109 Z2325 109),Z6758,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3018 43),(R Z7762 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3143 109),Z7791,(R u1 Z18 1)⟩,⟨Z999,(R Z4741 u8 8),Z999,Z999⟩,⟨(R u80 Z1670 80),(R Z5477 u22 22),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6822,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,Z3413,Z189,Z189⟩,⟨(R Z1146 u70 70),(R (R Z4866 u8 8) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1885,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R Z7006 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3656,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1361,Z5020,Z1361,Z1361⟩,⟨(R Z2074 u8 8),(R (R Z5786 u124 124) u126 126),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2773,Z7423,Z2773,Z2773⟩⟩,⟨⟨(R u80 Z758 80),Z3873,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1516,Z5291,Z1516,Z1516⟩,⟨(R u107 Z2236 107),Z6478,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2883,Z7649,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3235 u64 64),(R Z7829 u64 64),(R u1 Z38 1)⟩,⟨Z1021,(R (R Z4781 u8 8) u124 124),Z1021,Z1021⟩,⟨Z1756,(R (R Z5592 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6858,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3491,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1189 87),(R (R Z4895 u8 8) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1949,(R Z5678 u126 126),Z1949,Z1949⟩,⟨Z2648,Z7068,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z548 107),Z3737,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1392,(R Z5052 u126 126),Z1392,Z1392⟩,⟨Z2093,(R Z5852 u126 126),Z2093,Z2093⟩,⟨(R Z2810 u23 23),Z7468,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z3997 u8 8) u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,(R (R Z5341 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u43 Z2252 43),Z6588,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2928 113),Z7674,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3315 u124 124),(R Z7852 u64 64),(R u1 Z89 1)⟩,⟨Z1037,(R (R Z4804 u8 8) u22 22),Z1037,Z1037⟩,⟨Z1807,(R (R Z5608 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2519 113),(R Z6886 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3546,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z4942,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z1990,(R Z5723 u126 126),Z1990,Z1990⟩,⟨(R Z2678 u124 124),Z7147,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u80 Z597 80),Z3793,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1432,(R (R Z5237 u26 26) u90 90),Z1432,Z1432⟩,⟨Z2155,(R Z6050 u70 70),Z2155,Z2155⟩,⟨(R u87 Z2833 87),(R Z7511 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4423 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1609 87),Z5384,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2312 45),(R Z6719 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7733,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3352,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1082 87),(R Z4841 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1856,(R (R Z5628 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z6951 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3602,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1253,(R (R Z4986 u26 26) u90 90),Z1253,Z1253⟩,⟨Z2044,(R Z5759 u126 126),Z2044,Z2044⟩,⟨(R u113 Z2720 113),(R Z7237 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3829,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,Z5258,Z1471,Z1471⟩,⟨(R u43 Z2217 43),Z6402,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2867,Z7584,Z2867,Z2867⟩⟩,⟨⟨Z972,(R Z4506 u126 126),Z972,Z972⟩,⟨(R Z1647 u64 64),(R (R (R Z5432 u22 22) u26 26) u90 90),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2330 45),Z6784,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3042 107),(R Z7768 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3151 109),(R Z7796 u64 64),(R u65 Z22 65)⟩,⟨Z1003,(R Z4747 u8 8),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5481 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2435,(R Z6828 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z193,Z3432,Z193,Z193⟩,⟨(R u87 Z1177 87),(R Z4870 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1889,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1889,Z1889⟩,⟨(R u113 Z2613 113),(R Z7019 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3680,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1374,Z5036,Z1374,Z1374⟩,⟨Z2079,Z5792,Z2079,Z2079⟩,⟨(R Z2782 u126 126),Z7427,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3879,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1523,Z5297,Z1523,Z1523⟩,⟨(R u107 Z2240 107),Z6518,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2887,Z7655,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3241,Z7834,(R u1 Z42 1)⟩,⟨Z1025,(R Z4788 u8 8),Z1025,Z1025⟩,⟨Z1771,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6869,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3498,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1193 87),(R (R Z4902 u8 8) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1959,(R Z5696 u126 126),Z1959,Z1959⟩,⟨Z2652,Z7079,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z557 107),Z3758,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1409,Z5197,Z1409,Z1409⟩,⟨Z2098,(R Z5867 u124 124),Z2098,Z2098⟩,⟨Z2815,Z7475,Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4070 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1582,Z1582⟩,⟨(R u107 Z2273 107),(R Z6600 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2942,Z7679,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3319,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1042,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1042,Z1042⟩,⟨(R u107 Z1827 107),(R (R Z5612 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R Z6898 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3553,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1231 87),(R Z4949 u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z1994 u70 70),Z5734,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2682 49),Z7158,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z605,Z3800,Z605,Z605⟩,⟨Z1444,(R (R Z5241 u26 26) u90 90),Z1444,Z1444⟩,⟨Z2178,Z6145,Z2178,Z2178⟩,⟨Z2843,Z7532,Z2843,Z2843⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4432 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1613 87),(R Z5394 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2316 109),(R Z6728 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,Z7748,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3372,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1125,(R Z4848 u8 8),Z1125,Z1125⟩,⟨Z1863,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z6977 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3615,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1278 u26 26),(R (R Z4990 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2049,Z5767,Z2049,Z2049⟩,⟨Z2734,Z7280,Z2734,Z2734⟩⟩,⟨⟨(R u109 Z664 109),Z3843,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1490,Z5264,Z1490,Z1490⟩,⟨(R u43 Z2223 43),Z6418,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2871,(R Z7604 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z982,Z4527,Z982,Z982⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5437 u22 22) u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2335 45),Z6790,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,(R Z7775 u64 64),Z3067,Z3067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3078 u64 64),Z7782,(R u1 Z4 1)⟩,⟨Z992,(R Z4582 u126 126),Z992,Z992⟩,⟨(R u80 Z1663 80),(R (R (R Z5442 u22 22) u26 26) u90 90),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u109 Z2360 109),Z6800,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z177,Z3380,Z177,Z177⟩,⟨Z1134,(R (R Z4856 u8 8) u124 124),Z1134,Z1134⟩,⟨Z1876,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1876,Z1876⟩,⟨(R u49 Z2577 49),(R Z6995 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3632,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1299,Z5002,Z1299,Z1299⟩,⟨Z2055,Z5773,Z2055,Z2055⟩,⟨(R Z2756 u22 22),Z7401,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z3858,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1506,Z5271,Z1506,Z1506⟩,⟨(R u107 Z2228 107),Z6438,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2876,(R Z7626 u64 64),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3181 u64 64),(R Z7811 u64 64),(R u65 Z29 65)⟩,⟨Z1008,(R Z4772 u8 8),Z1008,Z1008⟩,⟨Z1742,(R Z5498 u22 22),Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),Z6848,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3462,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1182 87),(R Z4878 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z1924 109),Z5662,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,(R (R Z7030 u64 64) u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z519 43),Z3708,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1384,(R Z5044 u124 124),Z1384,Z1384⟩,⟨Z2085,Z5819,Z2085,Z2085⟩,⟨Z2787,(R Z7433 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z3884,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1547,(R Z5308 u126 126),Z1547,Z1547⟩,⟨(R u43 Z2245 43),Z6546,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2892,Z7662,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3263,(R Z7842 u64 64),(R u65 Z64 65)⟩,⟨Z1030,(R Z4793 u8 8),Z1030,Z1030⟩,⟨Z1779,(R (R Z5601 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2511 113),Z6874,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3506,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1198 87),Z4927,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1967,Z5709,Z1967,Z1967⟩,⟨Z2664,Z7114,Z2664,Z2664⟩⟩,⟨⟨(R Z586 u16 16),Z3763,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1418,(R Z5205 u124 124),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5903,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2820 87),(R Z7485 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4203 u26 26) u90 90),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1598 u23 23),Z5363,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 Z2300 45),(R Z6688 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2958,(R Z7687 u64 64),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z4831 u8 8) u26 26) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1840,(R (R Z5620 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u49 Z2529 49),(R Z6934 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z386,Z3575,Z386,Z386⟩,⟨(R u87 Z1237 87),(R (R Z4964 u22 22) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2017,(R Z5744 u124 124),Z2017,Z2017⟩,⟨(R u49 Z2699 49),(R Z7166 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5246 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2203,Z6302,Z2203,Z2203⟩,⟨Z2852,(R Z7545 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1618 87),(R Z5405 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2322 109),Z6742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3011 43),Z7756,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u45 Z3113 45),Z7787,(R u1 Z11 1)⟩,⟨Z996,(R Z4735 u8 8),Z996,Z996⟩,⟨(R u80 Z1667 80),(R Z5473 u22 22),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6819,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z186,Z3388,Z186,Z186⟩,⟨Z1143,(R Z4863 u8 8),Z1143,Z1143⟩,⟨Z1880,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1880,Z1880⟩,⟨(R u49 Z2590 49),(R Z7003 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z463,Z3641,Z463,Z463⟩,⟨(R Z1305 u90 90),Z5013,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2063,(R Z5783 u124 124),Z2063,Z2063⟩,⟨Z2764,Z7405,Z2764,Z2764⟩⟩,⟨⟨(R Z747 u16 16),Z3864,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1513,Z5276,Z1513,Z1513⟩,⟨(R u107 Z2233 107),Z6456,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2880,Z7646,Z2880,Z2880⟩⟩⟩,⟨⟨⟨Z35,Z3226,Z7823,Z35⟩,⟨Z1018,(R Z4776 u8 8),Z1018,Z1018⟩,⟨Z1753,(R (R Z5587 u26 26) u90 90),Z1753,Z1753⟩,⟨(R u49 Z2491 49),Z6853,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3467,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1186 87),(R Z4885 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1936 109),(R Z5669 u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2645,(R (R Z7036 u64 64) u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u43 Z531 43),Z3722,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1389,(R Z5048 u124 124),Z1389,Z1389⟩,⟨Z2090,(R Z5844 u124 124),Z2090,Z2090⟩,⟨Z2795,Z7457,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z820 80),(R Z3982 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5317 u22 22),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2249 43),(R Z6566 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2902 49),Z7669,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3312 u124 124) u126 126),(R Z7848 u64 64),(R u65 Z71 65)⟩,⟨Z1034,(R (R Z4797 u8 8) u126 126),Z1034,Z1034⟩,⟨Z1784,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R Z6880 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3524,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z4936,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z1981,(R Z5714 u124 124),Z1981,Z1981⟩,⟨(R Z2675 u124 124),Z7140,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z3769,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1423,(R Z5213 u22 22),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6007,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2828 87),Z7504,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4338 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u87 Z1603 87),Z5377,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2309 45),(R Z6710 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2972 u26 26),Z7708,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨Z139,Z3339,Z139,Z139⟩,⟨(R u87 Z1072 87),(R (R (R (R Z4835 u8 8) u26 26) u90 90) u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1850,(R (R Z5625 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R Z6943 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3591,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1244,(R (R Z4981 u26 26) u90 90),Z1244,Z1244⟩,⟨Z2022,Z5749,Z2022,Z2022⟩,⟨(R u113 Z2714 113),Z7190,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3825,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1467,(R Z5255 u124 124),Z1467,Z1467⟩,⟨(R u43 Z2213 43),Z6350,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2861 u64 64),(R Z7565 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(R (R (R Z4463 u26 26) u90 90) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1627,(R Z5416 u124 124),Z1627,Z1627⟩,⟨(R u109 Z2326 109),Z6779,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3019 43),Z7763,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3145 109),Z7792,(R u65 Z19 65)⟩,⟨Z1000,(R Z4743 u8 8),Z1000,Z1000⟩,⟨(R u80 Z1671 80),(R (R Z5478 u22 22) u124 124),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6823,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z190,Z3415,Z190,Z190⟩,⟨(R Z1147 u70 70),(R Z4867 u8 8),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1886,(R (R Z5649 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3658,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1362,(R Z5027 u126 126),Z1362,Z1362⟩,⟨(R Z2075 u8 8),(R Z5788 u126 126),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2776,Z7424,Z2776,Z2776⟩⟩,⟨⟨Z776,Z3874,Z776,Z776⟩,⟨Z1517,Z5293,Z1517,Z1517⟩,⟨(R u107 Z2237 107),(R Z6490 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2884,(R Z7651 u64 64),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3236 u64 64),(R Z7831 u64 64),(R u1 Z39 1)⟩,⟨Z1022,(R (R Z4782 u8 8) u126 126),Z1022,Z1022⟩,⟨Z1768,(R (R Z5593 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u49 Z2497 49),Z6860,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3493,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1190 87),(R (R Z4896 u8 8) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1950,Z5682,Z1950,Z1950⟩,⟨Z2649,Z7070,Z2649,Z2649⟩⟩,⟨⟨(R u107 Z551 107),Z3739,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1393,Z5053,Z1393,Z1393⟩,⟨Z2094,(R Z5854 u124 124),Z2094,Z2094⟩,⟨(R Z2811 u23 23),Z7471,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z3998 u8 8) u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,(R (R Z5342 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u107 Z2269 107),(R Z6597 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2930 113),Z7675,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3316 u124 124) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z4805 u8 8) u22 22),Z1038,Z1038⟩,⟨(R u107 Z1815 107),(R (R Z5609 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z6887 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3547,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1228 87),Z4943,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z1991 u70 70),Z5724,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2679 u124 124),Z7152,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z599,Z3794,Z599,Z599⟩,⟨Z1433,(R (R Z5238 u26 26) u90 90),Z1433,Z1433⟩,⟨Z2175,(R Z6056 u70 70),Z2175,Z2175⟩,⟨Z2834,Z7522,Z2834,Z2834⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4426 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1610,Z5386,Z1610,Z1610⟩,⟨(R u109 Z2313 109),(R Z6722 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7737,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3353,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1083 87),(R Z4843 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1858,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z6959 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3610,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1254,(R (R Z4987 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2046,Z5764,Z2046,Z2046⟩,⟨(R u113 Z2725 113),(R Z7256 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3830,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1477,Z5260,Z1477,Z1477⟩,⟨(R u43 Z2218 43),Z6406,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2868,(R Z7587 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u87 Z979 87),(R Z4508 u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5433 u22 22) u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z6786,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3044 107),Z7769,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3153 u126 126),Z7797,(R u65 Z24 65)⟩,⟨Z1004,(R (R Z4748 u8 8) u124 124),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5483 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),Z6833,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3434,Z194,Z194⟩,⟨(R u87 Z1178 87),(R Z4871 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1890,Z5653,Z1890,Z1890⟩,⟨(R u113 Z2614 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3683,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1375,Z5037,Z1375,Z1375⟩,⟨Z2080,(R Z5793 u124 124),Z2080,Z2080⟩,⟨Z2783,Z7428,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3880,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5302,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2241 107),(R Z6530 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2888,Z7656,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3258,(R Z7836 u64 64),(R u1 Z43 1)⟩,⟨Z1026,(R Z4789 u8 8),Z1026,Z1026⟩,⟨Z1772,(R (R Z5597 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6870,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3500,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1194 87),(R (R Z4903 u8 8) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1961,(R Z5699 u124 124),Z1961,Z1961⟩,⟨Z2653,Z7089,Z2653,Z2653⟩⟩,⟨⟨(R u107 Z558 107),Z3759,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1410,Z5198,Z1410,Z1410⟩,⟨Z2099,(R Z5868 u126 126),Z2099,Z2099⟩,⟨Z2816,Z7476,Z2816,Z2816⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4072 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1584,Z1584⟩,⟨(R u107 Z2277 107),(R Z6626 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2946,(R Z7681 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3320,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1062,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1062,Z1062⟩,⟨(R u107 Z1828 107),(R (R Z5613 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z6902 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3555,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1232 87),(R Z4950 u126 126),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z1995 u70 70),Z5737,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2687 49),Z7160,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z607,Z3810,Z607,Z607⟩,⟨Z1456,(R (R Z5242 u26 26) u90 90),Z1456,Z1456⟩,⟨Z2195,Z6147,Z2195,Z2195⟩,⟨Z2844,Z7534,Z2844,Z2844⟩⟩,⟨⟨Z936,(R (R Z4440 u26 26) u90 90),Z936,Z936⟩,⟨Z1614,Z5398,Z1614,Z1614⟩,⟨(R u109 Z2317 109),(R (R Z6730 u64 64) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3002 43),Z7750,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3373,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1126,(R Z4849 u8 8),Z1126,Z1126⟩,⟨Z1864,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R Z6978 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3616,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1279 u26 26),Z4992,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2050,Z5769,Z2050,Z2050⟩,⟨Z2742,(R Z7282 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3845,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1493,(R Z5265 u124 124),Z1493,Z1493⟩,⟨(R u43 Z2224 43),Z6422,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2872,Z7608,Z2872,Z2872⟩⟩,⟨⟨Z986,Z4529,Z986,Z986⟩,⟨Z1656,(R (R (R Z5438 u22 22) u26 26) u90 90),Z1656,Z1656⟩,⟨(R u45 Z2337 45),(R Z6792 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3073 u64 64),Z7776,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3105,Z7783,(R u1 Z8 1)⟩,⟨Z993,Z4589,Z993,Z993⟩,⟨Z1664,(R Z5445 u22 22),Z1664,Z1664⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6801,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z179,Z3382,Z179,Z179⟩,⟨Z1136,(R Z4858 u8 8),Z1136,Z1136⟩,⟨Z1877,(R (R Z5642 u26 26) u90 90),Z1877,Z1877⟩,⟨(R u49 Z2578 49),(R Z6997 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3633,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1301 u90 90),Z5007,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2057,(R Z5777 u126 126),Z2057,Z2057⟩,⟨(R Z2757 u22 22),Z7402,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z3860,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1507,Z5272,Z1507,Z1507⟩,⟨(R u107 Z2229 107),Z6442,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2877,(R Z7629 u64 64),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3182 u64 64),(R Z7816 u64 64),(R u65 Z30 65)⟩,⟨Z1009,(R Z4773 u8 8),Z1009,Z1009⟩,⟨Z1743,(R Z5499 u22 22),Z1743,Z1743⟩,⟨(R u80 Z2481 80),Z6850,(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3463,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1183 87),(R Z4879 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1925 109),Z5663,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2633,(R Z7031 u70 70),Z2633,Z2633⟩⟩,⟨⟨(R u43 Z521 43),Z3712,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1385,(R Z5045 u126 126),Z1385,Z1385⟩,⟨Z2086,(R Z5825 u124 124),Z2086,Z2086⟩,⟨Z2789,Z7448,Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z3885,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u78 Z1548 78),Z5309,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2246 43),Z6550,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2893,(R Z7666 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3298,Z7843,(R u65 Z65 65)⟩,⟨Z1031,(R Z4794 u8 8),Z1031,Z1031⟩,⟨Z1780,(R (R Z5602 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2512 113),Z6875,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3517,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1199 87),Z4932,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1970,Z5710,Z1970,Z1970⟩,⟨Z2667,Z7116,Z2667,Z2667⟩⟩,⟨⟨(R Z587 u16 16),Z3764,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1419,(R Z5206 u126 126),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5978,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2821,(R Z7500 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4204 u26 26) u90 90),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1599,(R Z5370 u124 124),Z1599,Z1599⟩,⟨(R u45 Z2301 45),Z6694,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2960,Z7688,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z4832 u8 8) u26 26) u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1843,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1843,Z1843⟩,⟨(R u49 Z2530 49),(R Z6939 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3578,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1239,(R Z4965 u22 22),Z1239,Z1239⟩,⟨Z2018,(R Z5745 u126 126),Z2018,Z2018⟩,⟨(R u113 Z2708 113),Z7167,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3818,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1464 u124 124),Z5247,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2204,Z6304,Z2204,Z2204⟩,⟨Z2853,Z7552,Z2853,Z2853⟩⟩,⟨⟨Z960,(R (R (R Z4460 u26 26) u90 90) u124 124),Z960,Z960⟩,⟨Z1621,(R Z5409 u124 124),Z1621,Z1621⟩,⟨(R u109 Z2323 109),Z6745,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3015 43),(R Z7758 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3115 45),Z7788,(R u1 Z12 1)⟩,⟨Z997,(R (R (R Z4738 u8 8) u26 26) u90 90),Z997,Z997⟩,⟨(R u80 Z1668 80),(R Z5474 u22 22),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6820,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z187,Z3390,Z187,Z187⟩,⟨(R Z1144 u70 70),(R Z4864 u8 8),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1882,(R (R Z5646 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u49 Z2591 49),(R Z7004 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,⟨Z1306,Z5016,Z1306,Z1306⟩,⟨Z2066,(R Z5784 u126 126),Z2066,Z2066⟩,⟨Z2770,Z7406,Z2770,Z2770⟩⟩,⟨⟨(R Z748 u16 16),Z3866,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1514,Z5277,Z1514,Z1514⟩,⟨(R u107 Z2234 107),Z6458,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2881,Z7647,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3232 u64 64),Z7825,(R u1 Z36 1)⟩,⟨Z1019,(R Z4777 u8 8),Z1019,Z1019⟩,⟨Z1754,(R (R Z5588 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2492 49),(R Z6855 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3488,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1187 87),(R Z4893 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1939,(R Z5670 u126 126),Z1939,Z1939⟩,⟨Z2646,Z7041,Z2646,Z2646⟩⟩,⟨⟨(R u107 Z542 107),Z3733,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1390,(R Z5049 u126 126),Z1390,Z1390⟩,⟨Z2091,(R Z5845 u126 126),Z2091,Z2091⟩,⟨Z2808,(R Z7460 u64 64),Z2808,Z2808⟩⟩,⟨⟨(R u80 Z822 80),(R Z3983 u8 8),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1572,(R (R Z5324 u22 22) u124 124),Z1572,Z1572⟩,⟨(R u43 Z2250 43),(R Z6568 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2921 113),(R Z7672 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z3313 u124 124) u126 126),(R Z7850 u64 64),(R Z87 u70 70)⟩,⟨Z1035,(R Z4798 u8 8),Z1035,Z1035⟩,⟨(R u43 Z1789 43),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R Z6882 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z333,Z3525,Z333,Z333⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z4939 u26 26) u90 90),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1983,(R Z5715 u126 126),Z1983,Z1983⟩,⟨(R Z2676 u124 124),Z7141,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u80 Z592 80),Z3773,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1430,(R (R Z5235 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6008,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2829 87),Z7506,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z921,(R (R Z4421 u26 26) u90 90),Z921,Z921⟩,⟨Z1605,(R Z5379 u124 124),Z1605,Z1605⟩,⟨(R u45 Z2310 45),(R Z6713 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7711 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3341,Z141,Z141⟩,⟨Z1076,(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),Z1076,Z1076⟩,⟨Z1851,(R (R Z5626 u26 26) u90 90),Z1851,Z1851⟩,⟨(R u113 Z2550 113),(R Z6947 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3598,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1245,(R (R Z4982 u26 26) u90 90),Z1245,Z1245⟩,⟨Z2032,(R (R Z5750 u124 124) u126 126),Z2032,Z2032⟩,⟨(R u113 Z2718 113),Z7195,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3826,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1468,(R Z5256 u126 126),Z1468,Z1468⟩,⟨(R u43 Z2214 43),Z6356,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2864 u64 64),Z7573,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4466 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1630,(R Z5417 u126 126),Z1630,Z1630⟩,⟨(R u109 Z2327 109),Z6781,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3037 107),(R Z7765 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3147 109),(R Z7793 u64 64),(R u65 Z20 65)⟩,⟨Z1001,(R Z4745 u8 8),Z1001,Z1001⟩,⟨Z1673,(R (R Z5479 u22 22) u126 126),Z1673,Z1673⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6824,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z191,Z3417,Z191,Z191⟩,⟨(R u87 Z1175 87),(R Z4868 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1887,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R Z7010 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3672,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1365,Z5031,Z1365,Z1365⟩,⟨Z2076,Z5789,Z2076,Z2076⟩,⟨Z2779,Z7425,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z3875,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1518,Z5294,Z1518,Z1518⟩,⟨(R u107 Z2238 107),(R Z6492 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2885,Z7653,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3238,(R Z7832 u64 64),(R u1 Z40 1)⟩,⟨Z1023,(R Z4783 u8 8),Z1023,Z1023⟩,⟨Z1769,(R (R Z5594 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u49 Z2499 49),Z6863,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3495,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u87 Z1191 87),(R Z4897 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1955,(R Z5685 u126 126),Z1955,Z1955⟩,⟨Z2650,Z7075,Z2650,Z2650⟩⟩,⟨⟨(R u107 Z554 107),Z3741,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1407,(R Z5056 u126 126),Z1407,Z1407⟩,⟨Z2096,(R Z5862 u126 126),Z2096,Z2096⟩,⟨(R Z2812 u23 23),(R Z7473 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z3999 u8 8) u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1578,(R (R Z5346 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u107 Z2270 107),(R Z6598 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2934 113),(R Z7677 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3317,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1040,(R (R Z4806 u8 8) u22 22),Z1040,Z1040⟩,⟨(R u107 Z1818 107),(R (R Z5610 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z6889 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z342 87),Z3550,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1229 87),Z4944,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z1992 u70 70),Z5727,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2680 u124 124),Z7155,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u80 Z602 80),Z3795,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1434 u26 26),(R (R Z5239 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2176,(R (R Z6100 u64 64) u70 70),Z2176,Z2176⟩,⟨Z2840,Z7526,Z2840,Z2840⟩⟩,⟨⟨Z932,(R (R Z4428 u26 26) u90 90),Z932,Z932⟩,⟨Z1611,(R Z5387 u124 124),Z1611,Z1611⟩,⟨(R u109 Z2314 109),(R Z6724 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7740 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3357,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1093,(R Z4844 u8 8),Z1093,Z1093⟩,⟨Z1859,(R (R (R Z5630 u26 26) u90 90) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z6975 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z3613,Z406,Z406⟩,⟨(R Z1275 u26 26),(R (R (R Z4988 u26 26) u90 90) u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2047,(R Z5765 u124 124),Z2047,Z2047⟩,⟨(R u113 Z2726 113),Z7261,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3831,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1480,Z5261,Z1480,Z1480⟩,⟨(R u43 Z2221 43),Z6410,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2869,(R Z7596 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u87 Z980 87),Z4521,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5434 u22 22) u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),Z6787,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3045 107),Z7771,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3176,Z7798,(R u65 Z25 65)⟩,⟨Z1005,(R Z4750 u8 8),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5484 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),Z6842,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3437,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1179 87),(R Z4872 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z1892 45),Z5654,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),(R Z7022 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3684,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1381,(R Z5040 u126 126),Z1381,Z1381⟩,⟨Z2081,Z5798,Z2081,Z2081⟩,⟨(R Z2784 u126 126),Z7429,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u80 Z810 80),Z3881,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5304 u124 124),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨Z2242,Z6534,Z2242,Z2242⟩,⟨Z2889,Z7657,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3260,Z7837,(R u1 Z44 1)⟩,⟨Z1027,(R Z4790 u8 8),Z1027,Z1027⟩,⟨Z1774,(R (R Z5598 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6871,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3501,Z300,Z300⟩,⟨(R u87 Z1195 87),Z4921,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1962,(R Z5700 u126 126),Z1962,Z1962⟩,⟨Z2654,Z7111,Z2654,Z2654⟩⟩,⟨⟨Z559,Z3760,Z559,Z559⟩,⟨Z1411,Z5199,Z1411,Z1411⟩,⟨Z2100,(R (R Z5869 u124 124) u126 126),Z2100,Z2100⟩,⟨(R u87 Z2817 87),(R Z7478 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4114 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1585,(R (R Z5351 u26 26) u90 90),Z1585,Z1585⟩,⟨(R Z2294 u124 124),(R Z6672 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z2947,Z7682,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z4828 u8 8) u26 26) u90 90),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u107 Z1830 107),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),(R Z6905 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z348,Z3557,Z348,Z348⟩,⟨(R u87 Z1233 87),(R (R (R Z4953 u22 22) u26 26) u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1996,(R Z5740 u124 124),Z1996,Z1996⟩,⟨(R u49 Z2688 49),Z7161,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u80 Z608 80),Z3811,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1460 u90 90),(R (R Z5243 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨Z2846,Z7535,Z2846,Z2846⟩⟩,⟨⟨Z956,(R (R Z4449 u26 26) u90 90),Z956,Z956⟩,⟨(R u87 Z1615 87),(R Z5400 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2319 109),Z6733,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3005 43),(R Z7753 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z173,Z3375,Z173,Z173⟩,⟨Z1128,(R Z4851 u8 8),Z1128,Z1128⟩,⟨Z1866,(R (R Z5637 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R Z6979 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3618,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1292,Z4997,Z1292,Z1292⟩,⟨Z2051,Z5770,Z2051,Z2051⟩,⟨Z2748,(R Z7289 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z3847,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1494,(R Z5266 u126 126),Z1494,Z1494⟩,⟨(R u43 Z2225 43),Z6426,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2873,(R Z7611 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z989,Z4531,Z989,Z989⟩,⟨Z1658,(R (R (R Z5439 u22 22) u26 26) u90 90),Z1658,Z1658⟩,⟨(R u109 Z2356 109),Z6794,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3074 u64 64),Z7778,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3108 45),Z7784,(R u1 Z9 1)⟩,⟨Z994,(R Z4730 u126 126),Z994,Z994⟩,⟨(R u80 Z1665 80),(R (R Z5451 u22 22) u124 124),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6805 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z180,Z3384,Z180,Z180⟩,⟨Z1139,(R Z4859 u8 8),Z1139,Z1139⟩,⟨Z1878,(R (R Z5643 u26 26) u90 90),Z1878,Z1878⟩,⟨(R u49 Z2579 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3635,Z455,Z455⟩,⟨(R Z1302 u90 90),(R Z5010 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2060,(R Z5780 u124 124),Z2060,Z2060⟩,⟨(R Z2759 u22 22),Z7403,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z724,Z3861,Z724,Z724⟩,⟨Z1509,Z5273,Z1509,Z1509⟩,⟨(R u107 Z2230 107),(R Z6446 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2878,(R Z7631 u64 64),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3184 u64 64),Z7820,(R u65 Z32 65)⟩,⟨Z1016,(R Z4774 u8 8),Z1016,Z1016⟩,⟨Z1748,(R (R Z5503 u22 22) u124 124),Z1748,Z1748⟩,⟨Z2482,Z6851,Z2482,Z2482⟩⟩,⟨⟨(R u1 Z213 1),Z3464,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1184 87),(R Z4882 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1930 109),Z5665,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2636,(R (R Z7033 u64 64) u70 70),Z2636,Z2636⟩⟩,⟨⟨(R u43 Z522 43),Z3716,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1387,Z5046,Z1387,Z1387⟩,⟨Z2087,Z5834,Z2087,Z2087⟩,⟨Z2790,(R Z7452 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z3886,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u78 Z1553 78),(R Z5312 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2247 43),Z6552,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2895 49),Z7667,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3299,(R Z7845 u64 64),(R u65 Z69 65)⟩,⟨Z1032,(R Z4795 u8 8),Z1032,Z1032⟩,⟨Z1781,(R (R Z5603 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R Z6877 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3519,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1201,Z4933,Z1201,Z1201⟩,⟨Z1972,Z5711,Z1972,Z1972⟩,⟨Z2670,(R Z7117 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z588 u16 16),Z3765,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1420,Z5207,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6005,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2822 87),Z7502,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4318 u22 22) u26 26) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u87 Z1600 87),Z5372,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2306 45),(R Z6698 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2970 u26 26),Z7701,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3328,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1070 87),(R (R (R Z4833 u8 8) u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1847,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2531 49),(R Z6940 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3581,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1240,(R (R Z4979 u26 26) u90 90),Z1240,Z1240⟩,⟨Z2020,(R Z5747 u124 124),Z2020,Z2020⟩,⟨(R u113 Z2712 113),(R Z7169 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3820,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5248,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2206,Z6312,Z2206,Z2206⟩,⟨Z2856,(R Z7556 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z962 u23 23),(R (R (R Z4461 u26 26) u90 90) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1625,(R Z5410 u126 126),Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R Z6747 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3016 43),Z7759,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u45 Z3121 45),(R Z7790 u64 64),(R u1 Z14 1)⟩,⟨Z998,(R Z4739 u8 8),Z998,Z998⟩,⟨Z1669,(R Z5476 u22 22),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6821,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z188,Z3412,Z188,Z188⟩,⟨(R Z1145 u70 70),(R (R Z4865 u8 8) u124 124),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1884,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R Z7005 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3654,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1360,(R Z5019 u126 126),Z1360,Z1360⟩,⟨(R Z2072 u8 8),Z5785,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2772,(R Z7410 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R Z749 u16 16),Z3868,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1515,Z5284,Z1515,Z1515⟩,⟨(R u107 Z2235 107),Z6476,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2882,Z7648,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3234 u64 64),(R Z7826 u64 64),(R u1 Z37 1)⟩,⟨Z1020,(R Z4779 u8 8),Z1020,Z1020⟩,⟨Z1755,(R (R Z5589 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2495 49),Z6857,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3489,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1188 87),(R Z4894 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1943,Z5671,Z1943,Z1943⟩,⟨Z2647,Z7047,Z2647,Z2647⟩⟩,⟨⟨(R u107 Z547 107),Z3735,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1391,Z5050,Z1391,Z1391⟩,⟨Z2092,Z5846,Z2092,Z2092⟩,⟨(R Z2809 u23 23),Z7463,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u80 Z828 80),(R Z3984 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1573,(R (R Z5340 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u43 Z2251 43),Z6586,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2924 113),Z7673,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z88,(R Z3314 u126 126),(R Z7851 u64 64),Z88⟩,⟨Z1036,(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),Z1036,Z1036⟩,⟨(R u43 Z1801 43),(R (R Z5607 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),(R Z6883 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3545,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z4940,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z1986,Z5716,Z1986,Z1986⟩,⟨Z2677,(R Z7144 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u80 Z596 80),Z3774,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1431,(R (R Z5236 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6028 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2831 87),Z7507,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z922,(R (R Z4422 u26 26) u90 90),Z922,Z922⟩,⟨(R u87 Z1607 87),Z5381,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2311 45),(R Z6716 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7722 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z161,Z3351,Z161,Z161⟩,⟨Z1077,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1077,Z1077⟩,⟨Z1853,(R (R Z5627 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z6950 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z398,Z3601,Z398,Z398⟩,⟨Z1246,(R (R Z4985 u26 26) u90 90),Z1246,Z1246⟩,⟨Z2043,(R Z5752 u126 126),Z2043,Z2043⟩,⟨(R u113 Z2719 113),(R Z7226 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3828,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1469,Z5257,Z1469,Z1469⟩,⟨(R u43 Z2216 43),Z6384,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2866 u64 64),(R Z7577 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4468 u26 26) u90 90),Z970,Z970⟩,⟨Z1636,(R (R (R Z5431 u22 22) u26 26) u90 90),Z1636,Z1636⟩,⟨(R u109 Z2328 109),Z6783,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3041 107),(R Z7767 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3150 109),(R Z7795 u64 64),(R u65 Z21 65)⟩,⟨Z1002,(R Z4746 u8 8),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5480 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6826,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z192,Z3418,Z192,Z192⟩,⟨(R u87 Z1176 87),(R Z4869 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1888,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2612 113),(R Z7011 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3675,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1371,(R Z5034 u126 126),Z1371,Z1371⟩,⟨Z2078,Z5790,Z2078,Z2078⟩,⟨(R Z2781 u126 126),Z7426,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z3878,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1519,(R Z5296 u126 126),Z1519,Z1519⟩,⟨(R u107 Z2239 107),Z6494,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2886,Z7654,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3239,Z7833,(R u1 Z41 1)⟩,⟨Z1024,(R (R (R Z4786 u8 8) u26 26) u90 90),Z1024,Z1024⟩,⟨Z1770,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2500 49),(R Z6868 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3496,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1192 87),(R (R Z4899 u8 8) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1956,(R Z5691 u126 126),Z1956,Z1956⟩,⟨Z2651,Z7076,Z2651,Z2651⟩⟩,⟨⟨(R u107 Z556 107),Z3756,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1408,(R (R Z5195 u26 26) u90 90),Z1408,Z1408⟩,⟨Z2097,(R (R Z5866 u124 124) u126 126),Z2097,Z2097⟩,⟨(R Z2813 u23 23),Z7474,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4000 u8 8) u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,(R (R Z5347 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u107 Z2272 107),(R Z6599 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2937 113),Z7678,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1041,(R (R Z4809 u8 8) u22 22),Z1041,Z1041⟩,⟨(R u107 Z1819 107),(R (R Z5611 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R Z6895 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3551,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1230 87),Z4946,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z1993 u70 70),Z5731,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2681,(R Z7157 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z603 80),Z3799,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1435 u26 26),(R (R Z5240 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨Z2841,(R Z7530 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4430 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1612 87),Z5389,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2315 109),(R Z6725 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7747 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z165,Z3359,Z165,Z165⟩,⟨Z1122,(R (R Z4846 u8 8) u124 124),Z1122,Z1122⟩,⟨Z1862,(R (R Z5633 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z6976 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3614,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1276 u26 26),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2048,(R Z5766 u126 126),Z2048,Z2048⟩,⟨Z2731,(R Z7264 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u109 Z663 109),Z3842,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1489,Z5262,Z1489,Z1489⟩,⟨(R u43 Z2222 43),Z6414,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2870,Z7601,Z2870,Z2870⟩⟩,⟨⟨(R u87 Z981 87),Z4523,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5435 u22 22) u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z6788,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3047 u124 124),Z7772,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3179 u64 64),Z7804,(R u65 Z27 65)⟩,⟨Z1006,(R Z4768 u8 8),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5485 u22 22) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6843,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z199 1),Z3439,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u87 Z1180 87),(R Z4875 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z1910 45),Z5657,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨(R u113 Z2617 113),(R Z7024 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3690,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1382,Z5042,Z1382,Z1382⟩,⟨Z2082,(R Z5800 u126 126),Z2082,Z2082⟩,⟨(R Z2785 u126 126),Z7431,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z3882,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5305 u126 126),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2243 43),Z6540,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2890,(R Z7659 u64 64),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3261,(R Z7839 u64 64),(R u1 Z45 1)⟩,⟨Z1028,(R Z4791 u8 8),Z1028,Z1028⟩,⟨Z1775,(R (R Z5599 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6872,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z315,Z3503,Z315,Z315⟩,⟨(R u87 Z1196 87),(R (R Z4924 u26 26) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1964,(R Z5703 u126 126),Z1964,Z1964⟩,⟨Z2660,Z7112,Z2660,Z2660⟩⟩,⟨⟨Z565,Z3761,Z565,Z565⟩,⟨Z1412,Z5200,Z1412,Z1412⟩,⟨Z2101,(R Z5870 u124 124),Z2101,Z2101⟩,⟨Z2818,(R Z7482 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4201 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1588,Z5353,Z1588,Z1588⟩,⟨(R u45 Z2298 45),Z6674,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2949,(R Z7684 u64 64),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z4829 u8 8) u26 26) u90 90),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1833,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z6910 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3560,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u87 Z1234 87),(R Z4954 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2003,(R Z5741 u126 126),Z2003,Z2003⟩,⟨(R u49 Z2693 49),(R Z7162 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u80 Z610 80),Z3813,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R Z5244 u26 26) u90 90) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2201,Z6296,Z2201,Z2201⟩,⟨Z2847,(R Z7538 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4450 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1616 87),(R Z5401 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2320 109),Z6734,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3007 43),Z7754,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z174,Z3376,Z174,Z174⟩,⟨Z1130,(R Z4854 u8 8),Z1130,Z1130⟩,⟨Z1867,(R (R Z5638 u26 26) u90 90),Z1867,Z1867⟩,⟨Z2575,(R (R Z6981 u64 64) u70 70),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z437 65),Z3619,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1293,(R Z4999 u124 124),Z1293,Z1293⟩,⟨Z2052,(R Z5771 u124 124),Z2052,Z2052⟩,⟨Z2751,(R Z7291 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3848,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1497,Z5267,Z1497,Z1497⟩,⟨(R u107 Z2226 107),Z6430,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2874,(R Z7617 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z990,(R Z4546 u126 126),Z990,Z990⟩,⟨(R u80 Z1661 80),(R (R (R (R Z5440 u22 22) u26 26) u90 90) u124 124),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 Z2357 109),Z6796,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3075 u64 64),Z7779,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32318 ok32318)
