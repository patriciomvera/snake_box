import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s25237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 123154966773776) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734143692805) (lf 113263388508236) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101206689) (lf 8707718961494147710984) (lf 15101206689) (lf 15101206689))) (node (node (lf 79791760605869320014209028) (lf 3195235) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7315218445) (lf 100059182333980) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939109294114897932) (lf 9371900858127027437632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 8560226075896518934540) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 109964249595932) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098979476296319140) (lf 1080976068271767580) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 132505178595473) (lf 122606285078542) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 1062942981286101034) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910023) (lf 1135014320695902262) (lf 1677910023) (lf 1677910023)) (node (lf 483381) (lf 1008906378532012072) (lf 483381) (lf 483381)) (node (lf 14564368585) (lf 1004417077924724784) (lf 14564368585) (lf 14564368585)) (node (lf 17114833147) (lf 8707800042780114944038) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8265069165716397735952) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 139654083887216) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 738678309214519308) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 62125695639569) (lf 14227767324) (lf 62125695639569) (lf 62125695639569)) (node (lf 8117504253868195217548) (lf 9298086866831360507980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 8707655914397899292686) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114910844559503) (lf 900827138461597726) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407757334) (lf 10603528222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679955) (lf 116010289201200) (lf 679955) (lf 679955)) (node (lf 16846315699) (lf 1071971071261786192) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 1144021520621748288) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1080977167783411752) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1071972723750453328) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980484317) (lf 8707800044979138199594) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 954846689523728408) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 9371783759039157452854) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 6789140486433576091660) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602945179827) (lf 900819985864507420) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967695) (lf 950356287525617672) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 8707601874500905631764) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339638497305) (lf 138549069316126) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002017000365523092) (lf 1004407181514620964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 8781415881189735350308) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080612379) (lf 1135030264486920288) (lf 2080612379) (lf 2080612379)) (node (lf 140200686117047) (lf 123157382692916) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 8781316786604770230280) (lf 1810525) (lf 1810525)) (node (lf 2089185) (lf 8707908134668730171440) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 8265006119719660945432) (lf 31339370061833) (lf 31339370061833)) (node (lf 7181295691) (lf 9298239979323086733370) (lf 7181295691) (lf 7181295691)) (node (lf 16040911047) (lf 9002776796880513089548) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124972175) (lf 878301993096364056) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639461) (lf 918839882200645660) (lf 3825639461) (lf 3825639461)) (node (lf 53331750395977) (lf 950352989259120652) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 936838893184614436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980840616371656237060) (lf 16912769148) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3959840811) (lf 9372080983420424912926) (lf 3959840811) (lf 3959840811)) (node (lf 2023635) (lf 1004407181917274154) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 8781505953182282924068) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521357615255) (lf 86871082516496) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691323553) (lf 116560715481146) (lf 106115691323553) (lf 106115691323553)) (node (lf 1135030266232471756) (lf 8707610875103090622472) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227907) (lf 8781713156148537688168) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 9297996761853464100880) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747322053) (lf 116562057658446) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187))) (node (node (lf 84122371432581) (lf 3211625) (lf 84122371432581) (lf 84122371432581)) (node (lf 892977) (lf 113254932480028) (lf 892977) (lf 892977)) (node (lf 112713566560397) (lf 9298239982621621616704) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 8707908114877520871436) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750796) (lf 116561319460892) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1499191) (lf 1008919572671741980) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 1004399483456716814) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 1062946279820984368) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691175943) (lf 1080971125435793466) (lf 3691175943) (lf 3691175943)) (node (lf 1024059) (lf 1008908577555300392) (lf 1024059) (lf 1024059)) (node (lf 1843417) (lf 1062972119417978928) (lf 1843417) (lf 1843417)) (node (lf 17114816699) (lf 7674638261661448142890) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 125356406513826) (lf 83565568294936) (lf 125356406513826) (lf 125356406513826)) (node (lf 15503843527) (lf 9371765743541136310324) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 801728703997820940) (lf 1990819) (lf 1990819))) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 16107700401) (lf 17046683676) (lf 16107700401) (lf 16107700401)) (node (lf 8707854109071898083468) (lf 8855446074954330406990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399416036) (lf 765699907515662356) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 97317584773261) (lf 1080971123556745246) (lf 97317584773261) (lf 97317584773261)) (node (lf 7010591510958326464662) (lf 1080950779504033822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 122608298491966) (lf 1728659) (lf 1728659)) (node (lf 68727329300565) (lf 6272640672762163413028) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330573028832560988168) (lf 1080973874818842696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356211743) (lf 1135030259721961512) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 5239505895649074839560) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 8707664940288851722288) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 102264782405656) (lf 31339370061863) (lf 31339370061863)) (node (lf 119311039013061) (lf 9371810780636921724982) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 8781388846397831544844) (lf 15638241445) (lf 15638241445))) (node (node (lf 112159850864778) (lf 107212047613968) (lf 112159850864778) (lf 112159850864778)) (node (lf 6863008549520194945170) (lf 1135007169977434140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125265038) (lf 950373879711924232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788374758) (lf 8707655917696434176020) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (node (lf 101717107974297) (lf 7084369466302363254814) (lf 101717107974297) (lf 101717107974297)) (node (lf 680007) (lf 1062972118612672548) (lf 680007) (lf 680007)) (node (lf 134705544077493) (lf 7674638258362913259556) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671579275) (lf 1144052852273938467) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866527) (lf 102266795671606) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321693) (lf 1062937482117349384) (lf 6510321693) (lf 6510321693)) (node (lf 2072817) (lf 7674674294856513683506) (lf 2072817) (lf 2072817)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 9298239960631389061144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 7822320312737077985344) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 7231916387398939181068) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600770206283894702214) (lf 1080971123154092056) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3557072917) (lf 1080969471201902620) (lf 3557072917) (lf 3557072917)) (node (lf 53331750395921) (lf 1004403881369075724) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992464) (lf 1098968479770247204) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516071190661) (lf 819754099167117364) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 12885426216) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 1044951123436044330) (lf 1826967) (lf 1826967)) (node (lf 2007273) (lf 8781713118765142343716) (lf 2007273) (lf 2007273))) (node (node (lf 105014166282383) (lf 918813493921382416) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526449) (lf 139650460008506) (lf 12953526449) (lf 12953526449)) (node (lf 778271) (lf 8560054936911655288840) (lf 778271) (lf 778271)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 123159530176596) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 6493893502061884063756) (lf 1925349) (lf 1925349))) (node (node (lf 684626317392527492) (lf 3162479) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1450033) (lf 139646432772124) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 8265060189303468556360) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 747685508603494414) (lf 1941613) (lf 1941613))) (node (node (lf 88520417992845) (lf 138551552344092) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638441930791) (lf 1135023662652096540) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178546321) (lf 122606285127700) (lf 132505178546321) (lf 132505178546321)) (node (lf 16174948529) (lf 1044936279357980728) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282175639) (lf 900827140743299136) (lf 12282175639) (lf 12282175639)) (node (lf 532509) (lf 927851479636181032) (lf 532509) (lf 532509)) (node (lf 1777817) (lf 1004417078461595704) (lf 1777817) (lf 1777817)) (node (lf 2072701) (lf 9002803834970951778346) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 900803493189877784) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 7822284277342989189172) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 936836692819181580) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281685136) (lf 900818886352863260) (lf 131954281685136) (lf 131954281685136)) (node (lf 100949364644900102929465414) (lf 9372081028500401651824) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399366860) (lf 936836693356052500) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 114909770817673) (lf 1335336) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651826838) (lf 102265185058846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 129757338665068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676543674628493180980) (lf 8560036937906308562980) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 101715094446217) (lf 1080976073842098252) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705591) (lf 1144052852273938472) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 6493884492663606050824) (lf 1826971) (lf 1826971)) (node (lf 17114816703) (lf 8707718983484380266544) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 138548666662936) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 7822284280641524072506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 6494019602851450667020) (lf 16443547845) (lf 16443547845))) (node (node (lf 43431850270731) (lf 864780748316999696) (lf 43431850270731) (lf 43431850270731)) (node (lf 8929061901273685835922) (lf 918836583665713180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 1062972116733624328) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983758) (lf 7674728321559367811092) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 15944596496403) (lf 13423370312) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416639129) (lf 9371783745845017919518) (lf 12416639129) (lf 12416639129)) (node (lf 974871) (lf 1004403883113906214) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 9002803831672416895012) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946329101) (lf 7822104113566684741648) (lf 1946329101) (lf 1946329101)) (node (lf 1144019871287656606) (lf 113261912113206) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241755165) (lf 6789140484234552836104) (lf 6241755165) (lf 6241755165)) (node (lf 16980385985) (lf 8560226100085774745656) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 810734797835190300) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 8781442889593360089100) (lf 16175145191) (lf 16175145191))) (node (node (lf 927828394254614662) (lf 13086556188) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101716973740181) (lf 927851479636181020) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843385361) (lf 1004410478438940684) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107241) (lf 1062940782262845478) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 810731505810817156) (lf 1080962877555081268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855786745484361882) (lf 15033172008) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 1071972721200316458) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1908921) (lf 8560081975002093977638) (lf 1908921) (lf 1908921))) (node (node (lf 8191210140627843104918) (lf 1134986279256391696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 116561118134336) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 7674638242969750470664) (lf 1826975) (lf 1826975)) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 7600977371862391160848) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 131956428636256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 6272559594774731063308) (lf 1925351) (lf 1925351))) (node (node (lf 900803498022609030) (lf 3457393) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4362477585) (lf 12885426204) (lf 4362477585) (lf 4362477585)) (node (lf 121509793800333) (lf 8855446071655795523656) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 882793497424855054) (lf 8389501005) (lf 8389501005))) (node (node (lf 97316511015049) (lf 819744752982736926) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307680295) (lf 1144037459110920220) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906933904) (lf 1098994317488193556) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852679219) (lf 1062953976402378814) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282224791) (lf 1008913531800387648) (lf 12282224791) (lf 12282224791)) (node (lf 1024053) (lf 1135017065582231592) (lf 1024053) (lf 1024053)) (node (lf 1007699) (lf 1071979319612260414) (lf 1007699) (lf 1007699)) (node (lf 16980599029) (lf 7674728333653995716650) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4630683653) (lf 3195197) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375714) (lf 1008889885857382424) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729259970569) (lf 9371954894725486215220) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 1098966279404814348) (lf 7852630117) (lf 7852630117))) (node (node (lf 5167521805) (lf 3383707) (lf 5167521805) (lf 5167521805)) (node (lf 92487031301390908245950482) (lf 1135006070465789980) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644899552838074382) (lf 1004392885984198664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 6272631656766815633428) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674566190327676371080) (lf 131954482479144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772813337) (lf 113260301500446) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406084) (lf 1004396186398179364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 7010528450110397169700) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969822190145161576596) (lf 1080980471888609364) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691405495) (lf 109963242962996) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 6493893499862860808200) (lf 2056395) (lf 2056395)) (node (lf 17114833137) (lf 8781532981377116962864) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 9371765728147973521432) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 9298086856935755857978) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 7674611223571009454092) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 1144021517400522768) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187621) (lf 1080966172666970140) (lf 3557187621) (lf 3557187621)) (node (lf 62127843434569) (lf 122606285062156) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 765702107344224292) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 9371810767442782191646) (lf 12953526425) (lf 12953526425)) (node (lf 1777863) (lf 950357389318963242) (lf 1777863) (lf 1777863)) (node (lf 2023655) (lf 8560118002699601379364) (lf 2023655) (lf 2023655))) (node (node (lf 10551960965571011592206) (lf 918813493921284112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592305) (lf 139650191573046) (lf 4362592305) (lf 4362592305)) (node (lf 16980386013) (lf 6494001586253917896712) (lf 16980386013) (lf 16980386013)) (node (lf 1144052859925168320) (lf 8707800059272789360708) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 352293) (lf 1080950779503951900) (lf 352293) (lf 352293)) (node (lf 100344827939109294114947140) (lf 8855365002464456196160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 8707718963693170966540) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898509) (lf 107214597963804) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973625493) (lf 1135017065582231580) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595533) (lf 1062965519932293132) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194321) (lf 828755800662409258) (lf 16175194321) (lf 16175194321))) (node (node (lf 954862087049461892) (lf 900827140072210486) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126002723126591642) (lf 1008905279020367912) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288969) (lf 1004403883784994864) (lf 6510288969) (lf 6510288969)) (node (lf 8523849851) (lf 8560118003799113007142) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357598865) (lf 102264245534736) (lf 88521357598865) (lf 88521357598865)) (node (lf 1663171) (lf 139650862661696) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 7674674271766769500168) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244301))))) (node (node (node (node (node (lf 155653) (lf 3358995) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 138548129792016) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 7674728314962298044424) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (node (lf 401445) (lf 102258474024988) (lf 401445) (lf 401445)) (node (lf 130306155323595) (lf 8855446067257749012544) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 8707800028486463782924) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 112163272884252) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296319124) (lf 1135019264605519900) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085556937) (lf 1004392886386851854) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 1071950180540858410) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691192343) (lf 1144021519950659638) (lf 3691192343) (lf 3691192343)) (node (lf 3959857181) (lf 1080963973643681832) (lf 3959857181) (lf 3959857181)) (node (lf 1777877) (lf 1044951123838697520) (lf 1777877) (lf 1777877)) (node (lf 16980599027) (lf 6789194546121779052586) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597587) (lf 3326245) (lf 1597587) (lf 1597587)) (node (lf 3557105701) (lf 8855364976076177129488) (lf 3557105701) (lf 3557105701)) (node (lf 13893181639) (lf 139654889193596) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 747685508469276684) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3195253) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446929) (lf 15033171996) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707800064226900869260) (lf 8855446073854818779212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 8707800029585975410702) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 88520417976457) (lf 918841536971112478) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957927) (lf 810734797835272222) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 122607358967856) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 1062977066146562152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428896601853558792) (lf 918844288233209928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356244535) (lf 1135020364117164072) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 1062977070374420584) (lf 1827037) (lf 1827037)) (node (lf 1139548161054703836) (lf 8707908131370195288106) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 1080947480969150488) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 7822284278442500816950) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 7674584201973245181964) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174300680324) (lf 3539327) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816485367955) (lf 918834384642424860) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297862) (lf 1004399483054063624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 9002749779680795328532) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 12215148598) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 139648580960286) (lf 35737953443865) (lf 35737953443865)) (node (lf 729159) (lf 1004417077119418404) (lf 729159) (lf 729159)) (node (lf 16443416757) (lf 6789194542823244169252) (lf 16443416757) (lf 16443416757))) (node (node (lf 3959660571) (lf 1144037463741677664) (lf 3959660571) (lf 3959660571)) (node (lf 140200686117023) (lf 131953475846196) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 765699906710355976) (lf 6510321749) (lf 6510321749)) (node (lf 2089153) (lf 8781695110963702595632) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 7822320290746845429784) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214667) (lf 9372080998813587701818) (lf 5302214667) (lf 5302214667)) (node (lf 16040911015) (lf 6567833600744187363340) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 878307490654584856) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639445) (lf 927847081589604380) (lf 3825639445) (lf 3825639445)) (node (lf 62127843418185) (lf 1004396184787566604) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 1044925284241702948) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516071190675) (lf 16913031292) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638576115755) (lf 12080021544) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 950367284923760682) (lf 1728663) (lf 1728663)) (node (lf 2023669) (lf 8707745998485074772004) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615247) (lf 819734300642836496) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575601) (lf 123157785346106) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 6494019600652427411464) (lf 794719) (lf 794719)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079192) (lf 7379562399781945344016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840344261) (lf 123159127523406) (lf 125907840344261) (lf 125907840344261)) (node (lf 942115) (lf 8781587002582412951560) (lf 942115) (lf 942115))) (node (node (lf 110510650499205) (lf 3260777) (lf 110510650499205) (lf 110510650499205)) (node (lf 303117) (lf 123151745089564) (lf 303117) (lf 303117)) (node (lf 130305886871693) (lf 9372081002112122585152) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 8781713105571002810380) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605750792) (lf 123158389325852) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638441930803) (lf 1080977167783411740) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556881) (lf 1004403881503293454) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175145169) (lf 828760198708920370) (lf 16175145169) (lf 16175145169))) (node (node (lf 10268893331) (lf 1135009371618508858) (lf 10268893331) (lf 10268893331)) (node (lf 8389091357) (lf 1135009369000722472) (lf 8389091357) (lf 8389091357)) (node (lf 15101272217) (lf 1071979318672736304) (lf 15101272217) (lf 15101272217)) (node (lf 16846315707) (lf 8560081977201117233194) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 1409359877) (lf 1409359877)) (node (lf 125355399856260) (lf 10200776728) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893165191) (lf 7084387492795500675124) (lf 13893165191) (lf 13893165191)) (node (lf 1597603) (lf 828750301762093068) (lf 1597603) (lf 1597603))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 16107577488) (lf 819754091852234780) (lf 16107577488) (lf 16107577488)) (node (lf 1695823) (lf 9298239993616737894484) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 792721505279934484) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114909770817677) (lf 1134996726899245086) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 1134993975837786142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 122609506451536) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 6494001601647080685604) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028832560971784) (lf 1135017070347386952) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956087) (lf 1144037459110920232) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 720652915320127496) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 7674674293757002055728) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 105563317338136) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 9298077847537477845046) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 6494001588452941152268) (lf 16443613413) (lf 16443613413))) (node (node (lf 112159649513604) (lf 878288798419763216) (lf 112159649513604) (lf 112159649513604)) (node (lf 8929061901273753084066) (lf 1144014369366392860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092016033906830) (lf 936823495659749384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080995317913796814) (lf 6789203541226405904404) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 9371765731446508404766) (lf 12416639157) (lf 12416639157)) (node (lf 778263) (lf 1071979317867429924) (lf 778263) (lf 778263)) (node (lf 9298262528114529304756) (lf 8560081973902582349860) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12550660251) (lf 1144052852273938499) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833759) (lf 105565330604086) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (node (lf 2072801) (lf 8707691962986127622194) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 102266058326154) (lf 9372080980121890029592) (lf 102266058326154) (lf 102266058326154)) (node (lf 15772278987) (lf 8265042170506912530496) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960349040680) (lf 7674638245168773726220) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 927820697673220230) (lf 1135014318682636312) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7852171301) (lf 1135012667535654940) (lf 7852171301) (lf 7852171301)) (node (lf 62127843418129) (lf 950363984375562252) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 765703206855852070) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117108257235077) (lf 837768497676632116) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610987) (lf 13422362664) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 1044957720505810986) (lf 2023623) (lf 2023623)) (node (lf 2007257) (lf 9003074047650059616292) (lf 2007257) (lf 2007257))) (node (node (lf 87421577519247) (lf 954842291477217296) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526433) (lf 109964048269376) (lf 12953526433) (lf 12953526433)) (node (lf 1843423) (lf 8707628889501600137224) (lf 1843423) (lf 1843423)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 8855301925681393827856) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 131955623329876) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 7674485122781442850828) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362477609) (lf 12080021532) (lf 4362477609) (lf 4362477609)) (node (lf 121510062301325) (lf 8855355999663247949896) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930637) (lf 765699907113009166) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316511015053) (lf 139648916504604) (lf 97316511015053) (lf 97316511015053)) (node (lf 65425170178103) (lf 1144030862041055260) (lf 65425170178103) (lf 65425170178103)) (node (lf 132506252353681) (lf 950352989795991572) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 1062950677867495480) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546515) (lf 918841539252813888) (lf 10671546515) (lf 10671546515)) (node (lf 1024065) (lf 954873077803057192) (lf 1024065) (lf 1024065)) (node (lf 761931) (lf 1044957721445335096) (lf 761931) (lf 761931)) (node (lf 8389615733) (lf 8707691958588081111082) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 918817891967795224) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874309) (lf 9298077846437966217268) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1044923083876270092) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 918833285130780700) (lf 32439284441139) (lf 32439284441139)) (node (lf 100948774286038799349235726) (lf 1004379691844468744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1062937482922655764) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 1597480) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653868811560468630) (lf 105563719991326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 130856850292846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101521842143284) (lf 8707610890496253411364) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 101715631349897) (lf 1135019269370642508) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705567) (lf 100067638165556) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 7674476113383164837896) (lf 1728715) (lf 1728715)) (node (lf 17114718399) (lf 7674728336952530599984) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 139648178307096) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 8265006138411358617658) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 6789167508031340363788) (lf 16443547813) (lf 16443547813))) (node (node (lf 43431850270727) (lf 878307490117713936) (lf 43431850270727) (lf 43431850270727)) (node (lf 1482805) (lf 927843783054671900) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 1004380791624548364) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 8781532965983954173972) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 13691805772) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703129) (lf 7527136360068471586846) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038938879508502) (lf 1044957720237375526) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 6789203550022498926628) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164980977407000588) (lf 9663905808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019321196298398) (lf 116560447045686) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8389369885) (lf 7674584199774221926408) (lf 8389369885) (lf 8389369885)) (node (lf 1974497) (lf 8707800052675719594040) (lf 1974497) (lf 1974497)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578863022218) (lf 837756396002066460) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 9002803818478277361676) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 1335324) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 954873077803057180) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192721) (lf 1004417075508805644) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194349) (lf 1071947981517602854) (lf 16175194349) (lf 16175194349))) (node (node (lf 954846693886673028) (lf 1144013272338382900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998078634) (lf 16107044904) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288981) (lf 1098994318964588586) (lf 6510288981) (lf 6510288981)) (node (lf 1777849) (lf 8707655927592038826022) (lf 1777849) (lf 1777849))) (node (node (lf 8191210140627843104910) (lf 1143993478645350416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 123158187999296) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 8560081958509419560968) (lf 1843297) (lf 1843297)) (lf 3293449)))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 8265060158517142978576) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 138553498501216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 6493920523659648335884) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609028) (lf 3482023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7583834161) (lf 13422362652) (lf 7583834161) (lf 7583834161)) (node (lf 130305886822541) (lf 9298167929425630068808) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630988) (lf 936836692953399310) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 114908697059465) (lf 878301993499017246) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638307680279) (lf 1135039055815114780) (lf 34638307680279) (lf 34638307680279)) (node (lf 8855446076609772716176) (lf 122606553661476) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 111830139851395719213236274) (lf 1071961175657136190) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 12282159239) (lf 12282159239)) (node (lf 8389042205) (lf 1008918473160097832) (lf 8389042205) (lf 8389042205)) (node (lf 1007691) (lf 1062965523690389572) (lf 1007691) (lf 1007691)) (node (lf 16980599021) (lf 8560172049193664806954) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 4630814725) (lf 4630814725)) (node (lf 126455045701766) (lf 1134990677302804504) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874249) (lf 9372080995515052818484) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 6125057699778824273932) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167620109) (lf 3408255) (lf 5167620109) (lf 5167620109)) (node (lf 92487031319405306755432466) (lf 1144013269854748700) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858300559) (lf 1004393985495842824) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438324303) (lf 6493992585651732906004) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638247921714299016) (lf 139651063988264) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737953558569) (lf 116558836432926) (lf 35737953558569) (lf 35737953558569)) (node (lf 8117540287063797563540) (lf 950356289404665892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549845) (lf 7674611236765148987428) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822186296669536392) (lf 1135023667417153620) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691405471) (lf 112162266251316) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 7674485120582419595272) (lf 1663131) (lf 1663131)) (node (lf 17114833121) (lf 8560226095687728234544) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 9297996766251510611992) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443753096) (lf 9298113878533520130106) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 8560054939110678544396) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 107212584484888) (lf 113809185431691) (lf 113809185431691)) (node (lf 3557187605) (lf 1135009369000722460) (lf 3557187605) (lf 3557187605)) (node (lf 62128917192783) (lf 950349690724188172) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 792723705108496420) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83417800140907063963435012) (lf 15033720928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 8855355976573503766558) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 950360687853895722) (lf 2023641) (lf 2023641)) (node (lf 2023607) (lf 8707691955289546227748) (lf 2023607) (lf 2023607))) (node (node (lf 10551960982613777399830) (lf 1008885487810871312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362543153) (lf 105565599039546) (lf 4362543153) (lf 4362543153)) (node (lf 14832804045) (lf 6789149491433807593480) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 8707908152260916215888) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2885984269) (lf 1134993975837704220) (lf 2885984269) (lf 2885984269)) (node (lf 100344237589254090412032012) (lf 8265096213702441074752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 8781505939988143390732) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 102265520603164) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 1144024264971190300) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912858316945) (lf 1062972117002059788) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194289) (lf 882798996190953514) (lf 16175194289) (lf 16175194289))) (node (node (lf 954862087250813060) (lf 918841538581725238) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 532539) (lf 1080962874132037672) (lf 532539) (lf 532539)) (node (lf 6510288921) (lf 1004407182319927344) (lf 6510288921) (lf 6510288921)) (node (lf 8389615675) (lf 8707691956389057855526) (lf 8389615675) (lf 8389615675))) (node (node (lf 106113677910169) (lf 105562780467216) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 8560117987306438590472) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244303))))) (node (node (node (node (node (lf 155655) (lf 3391763) (lf 155655) (lf 155655)) (node (lf 123705863905425) (lf 139647641436176) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681115941660810297348) (lf 123158993305676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877))) (node (node (lf 110510650499207) (lf 3309923) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315267621) (lf 105557411561500) (lf 7315267621) (lf 7315267621)) (node (lf 114912724082829) (lf 9298167925027583557696) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 8781587004781436207116) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398541) (lf 113260637044764) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098977826827436180) (lf 1144026463994478620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178579145) (lf 950352989393338382) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 1098971778305130538) (lf 16175177937) (lf 16175177937))) (node (node (lf 3691175955) (lf 878307492936286266) (lf 3691175955) (lf 3691175955)) (node (lf 8389091381) (lf 1135007169977434152) (lf 8389091381) (lf 8389091381)) (node (lf 14564368537) (lf 1044957720908464176) (lf 14564368537) (lf 14564368537)) (node (lf 16980599019) (lf 7010555475006696325162) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 8855446040869469945872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 6863008549512073887796) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 765699906978791436) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607889) (lf 16107044892) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 8781587005880947834894) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316510998665) (lf 954870333990141982) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015777091751) (lf 900806791724859422) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 122607895838776) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 1071986464424575084) (lf 2007157) (lf 2007157))) (node (node (lf 10330573011789929414664) (lf 927851487487967304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244511) (lf 1080980466318344232) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 1071984269629177960) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 9003074050948594499626) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 8265006136212335362102) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 8560027917512914272268) (lf 15906709733) (lf 15906709733))) (node (node (lf 918813498284261508) (lf 107214597963811) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133603213615283) (lf 954863182198259740) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191291231262545068174) (lf 1004403881100640264) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 6494019607249497178132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82814444134824463330082835) (lf 13087719478) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11511056563710617616424) (lf 6862999530218191224862) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 974937) (lf 1044957720103157796) (lf 974937) (lf 974937)) (node (lf 139104664461525) (lf 7010555471708161441828) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959676955) (lf 1135039060579942512) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309471) (lf 138550545711156) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 792721504474628104) (lf 6510321741) (lf 6510321741)) (node (lf 17114734817) (lf 8781713125362212110384) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 8855355973274968883224) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893214411) (lf 7527172407557188288576) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 6789194529629104635916) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955783) (lf 900827138058944536) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852204085) (lf 954868679756480540) (lf 7852204085) (lf 7852204085)) (node (lf 44535388905489) (lf 950356287794053132) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722499121) (lf 1062939682751217700) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108257235091) (lf 17046986878) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 12214255656) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827015) (lf 950373881993625642) (lf 1827015) (lf 1827015)) (node (lf 2023657) (lf 8707800041680603316260) (lf 2023657) (lf 2023657))) (node (node (lf 105014166282395) (lf 864770297587630096) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575585) (lf 131953878499386) (lf 12953575585) (lf 12953575585)) (node (lf 778319) (lf 7231889363602151653384) (lf 778319) (lf 778319)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 7527136352371890192400) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 138552290541646) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (node (lf 892965) (lf 131948911853596) (lf 892965) (lf 892965)) (node (lf 130306155323589) (lf 7600977402648716738632) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605734408) (lf 131954482479132) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 1008922871206674460) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579089) (lf 1004407180038225934) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145137) (lf 1062947379332612146) (lf 16175145137) (lf 16175145137))) (node (node (lf 10671562903) (lf 1135014320964337722) (lf 10671562903) (lf 10671562903)) (node (lf 532533) (lf 1008911876090232872) (lf 532533) (lf 532533)) (node (lf 1777865) (lf 1098994319367241776) (lf 1777865) (lf 1777865)) (node (lf 16846250171) (lf 8707655929791062081578) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682161262724) (lf 819738698689249304) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486430125394151096454) (lf 8264979113515059462196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 855771899526365196) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 131954281685136) (lf 837768490630152220) (lf 131954281685136) (lf 131954281685136)) (node (lf 61028331806735) (lf 9298240000213807661152) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399416012) (lf 801728704534691860) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 114910844559501) (lf 1135014319085289502) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076653869361651925142) (lf 98966650126366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610181) (lf 127558315409512) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798452) (lf 6789149506826970382372) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88520954912905) (lf 1144024269602144328) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 1135039055815114792) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 6051162634893771505672) (lf 1827019) (lf 1827019)) (node (lf 14093884494345342271550) (lf 8560118009296671146032) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 116558433779736) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 9298167919530025418806) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 6789149493632830849036) (lf 15906676933) (lf 15906676933))) (node (node (lf 112159850864772) (lf 13087408144) (lf 112159850864772) (lf 112159850864772)) (node (lf 8929043885775664726162) (lf 864793387331960860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1004417075240370184) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374734) (lf 9002812830075578630164) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013756563) (lf 13087801408) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719513) (lf 7084387480700872769566) (lf 106115288719513) (lf 106115288719513)) (node (lf 974919) (lf 950352991003951142) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 8707655926492527198244) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 1144052856904466556) (lf 12550627475) (lf 12550627475)) (node (lf 9371810785588751548574) (lf 109963377180726) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8389369941) (lf 6272631650169745866760) (lf 8389369941) (lf 8389369941)) (node (lf 2072769) (lf 9002839868166017318962) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 13745036271621) (lf 13745036271621)) (node (lf 128655344099490) (lf 86864103194652) (lf 128655344099490) (lf 128655344099490)) (node (lf 13893197963) (lf 8855337980866691924032) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 8560081960708442816524) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927828394321764490) (lf 1144021517937393688) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852171285) (lf 1144019866924613660) (lf 7852171285) (lf 7852171285)) (node (lf 62128917192777) (lf 1004407179904008204) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 828753601639153702) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136316053) (lf 878307492533633076) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816351084699) (lf 13825065000) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 1062965521945559082) (lf 1630359) (lf 1630359)) (node (lf 2007225) (lf 6789194543922755797030) (lf 2007225) (lf 2007225))) (node (node (lf 105014032031887) (lf 1008885487810969616) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953460897) (lf 112163071557696) (lf 12953460897) (lf 12953460897)) (node (lf 1827023) (lf 6789194527430081380360) (lf 1827023) (lf 1827023)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 7822320286348798918672) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 138552693194836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 8781289767206029213708) (lf 1876163) (lf 1876163))) (node (node (lf 900799099506311300) (lf 3375473) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288670225) (lf 12214255644) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323533) (lf 8265069196502723313736) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 792721504877281294) (lf 8389533805) (lf 8389533805))) (node (node (lf 114908697059469) (lf 139651063988252) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772698647) (lf 1080987063388209180) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609906966728) (lf 950356288330924052) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1990771) (lf 1098979474886524984) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 927847087293972544) (lf 12282159251) (lf 12282159251)) (node (lf 8389140509) (lf 1008916274136809512) (lf 8389140509) (lf 8389140509)) (node (lf 1007709) (lf 1071979319209607224) (lf 1007709) (lf 1007709)) (node (lf 8389566573) (lf 8707718980185845383210) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 927825091356753944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 9371900851529957670964) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1062937482385784844) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946296333) (lf 3506557) (lf 1946296333) (lf 1946296333)) (node (lf 92484965266054652776169490) (lf 927840484519739420) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465358) (lf 1004380791356112904) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574827) (lf 1071944682177413140) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114910844690577) (lf 107214597963816) (lf 114910844690577) (lf 114910844690577)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 1004393987374891044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 6494019616045590200356) (lf 16980549875) (lf 16980549875))) (node (node (lf 6789122479188201341064) (lf 1144026468625399884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216672799) (lf 102266661453876) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 8707493781512778776584) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 8560172052492199690288) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061861) (lf 7600878297068635340824) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560226109437932765320) (lf 9298023806540972556346) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 7010528436916257636364) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 1008913528579162128) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639475) (lf 954865381221548060) (lf 3825639475) (lf 3825639475)) (node (lf 44535523155985) (lf 950340894631034892) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946281) (lf 8781587009179482718228) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 13825761358) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 7822284265248361283614) (lf 12953526453) (lf 12953526453)) (node (lf 1777875) (lf 950356289807319082) (lf 1777875) (lf 1777875)) (node (lf 2023667) (lf 9002812838871671652388) (lf 2023667) (lf 2023667))) (node (node (lf 1302559) (lf 864770297587531792) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 8560027915313891016712) (lf 15101305045) (lf 15101305045)) (node (lf 1974465) (lf 8707908139066776682552) (lf 1974465) (lf 1974465)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288686629) (lf 918821190502694940) (lf 3288686629) (lf 3288686629)) (node (lf 44535388872717) (lf 7822347334334842257472) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 8560117989505461846028) (lf 16175145189) (lf 16175145189))) (node (node (lf 9346855575561) (lf 1597468) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1008916274136809500) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858317001) (lf 1044951121422778380) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107185) (lf 792727003643379754) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087250813074) (lf 1144021519816441908) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998078618) (lf 16912449576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385289) (lf 950357389721616432) (lf 5973385289) (lf 5973385289)) (node (lf 1108019664322756792) (lf 6789203551122010554406) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 8191210140627843072142) (lf 98965710602256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 131954281152576) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 8707655911099364409352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326217)))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 8855355968876922372112) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 139653010145376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 7674512144379207122956) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 13690830876) (lf 7583703057) (lf 7583703057)) (node (lf 130306960629901) (lf 8265069198701746569292) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 1098966279539032078) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 97317584773263) (lf 878304192522305566) (lf 97317584773263) (lf 97317584773263)) (node (lf 65425170161703) (lf 1144046255204073500) (lf 65425170161703) (lf 65425170161703)) (node (lf 696403) (lf 116009886548010) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 1062957274937262148) (lf 16846332147) (lf 16846332147))) (node (node (lf 6715326495144419672198) (lf 1080971125838446656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1024029) (lf 1080976068271767592) (lf 1024029) (lf 1024029)) (node (lf 614427) (lf 1098994320709419076) (lf 614427) (lf 614427)) (node (lf 16980549869) (lf 8707746001783609655338) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1143997876691763224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 7084387493895012302902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 6272631652368769122316) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816619602099) (lf 837769590141796380) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967751) (lf 950352988990685192) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438291535) (lf 6567779561946705330196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7674638256168252850316) (lf 12080021539) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35737953558553) (lf 123155906297886) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406036) (lf 1004399484933111844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549813) (lf 8560054952304818077732) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969822190145161576584) (lf 1144030866671910996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200686117051) (lf 113261777895476) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 720657313366704136) (lf 2056347) (lf 2056347)) (node (lf 17114833089) (lf 8707800048277673082928) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 7527136356769936703512) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 8855446063959214129210) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 8707628891700623392780) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 878288798956634136) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852171315) (lf 1144016568389681180) (lf 7852171315) (lf 7852171315)) (node (lf 53331750412305) (lf 1004392886252634124) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913457) (lf 801730904363253796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840614172431630340) (lf 15033983072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228341811) (lf 9298077834343338311710) (lf 4228341811) (lf 4228341811)) (node (lf 1777815) (lf 1004403883382341674) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 9002839860469435924516) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399822) (lf 1080943082922541072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047669808) (lf 109963645616186) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353237) (lf 7674593206973476683784) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 8781695128555888640080) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 352269) (lf 327708) (lf 352269) (lf 352269)) (node (lf 100344827885064449117683724) (lf 8855392024062220468288) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 7674728317161321299980) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 107214866432028) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 954875276826345500) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858284177) (lf 1071979316256817164) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507191877809) (lf 936842191719497770) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 4362559517) (lf 918834384642424872) (lf 4362559517) (lf 4362559517)) (node (lf 5973286937) (lf 950367285326413872) (lf 5973286937) (lf 5973286937)) (node (lf 8523833459) (lf 8781478932684030279718) (lf 8523833459) (lf 8523833459))) (node (node (lf 106113677910161) (lf 112159850332176) (lf 106113677910161) (lf 106113677910161)) (node (lf 46734412161093) (lf 123158724870216) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 8707691939896383438856) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375377))))) (node (node (node (node (node (lf 155659) (lf 3178773) (lf 155659) (lf 155659)) (node (lf 864779649745617040) (lf 6862999522521609830416) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 97926681115943859833552900) (lf 139651667968076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183))) (node (node (lf 110511187370119) (lf 3178857) (lf 110511187370119) (lf 110511187370119)) (node (lf 401421) (lf 109955994943516) (lf 401421) (lf 401421)) (node (lf 130305886871749) (lf 9371954901322555981888) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 9002947933666353479692) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 116559171977244) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098979476296204436) (lf 954876376337989660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912724066449) (lf 950356287928270862) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175177905) (lf 936845490254381104) (lf 16175177905) (lf 16175177905))) (node (node (lf 3691241495) (lf 918841538850160698) (lf 3691241495) (lf 3691241495)) (node (lf 483357) (lf 864793387331960872) (lf 483357) (lf 483357)) (node (lf 15101272265) (lf 1062965522348212272) (lf 15101272265) (lf 15101272265)) (node (lf 16980598971) (lf 7231916403891613597738) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 98967120789636) (lf 9298167898639304491024) (lf 98967120789636) (lf 98967120789636)) (node (lf 13490512007) (lf 7600878312461798129716) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 792721504743063564) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 12886352016) (lf 16912449564) (lf 12886352016) (lf 12886352016)) (node (lf 8707854107422429315212) (lf 8265096221399022469198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 738678309751390228) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114908697043081) (lf 1008913529518686238) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642841255) (lf 1008893184392364062) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 104464342736958) (lf 1990867) (lf 1990867)) (node (lf 68727329415253) (lf 1099008062188847212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10330573028832560988180) (lf 954873085252239432) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956091) (lf 1080987063388209192) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 1099008065611399276) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529118) (lf 6789203556619568693296) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 100065759117336) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 9298023804341949300790) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 8707601870102859120652) (lf 15638241477) (lf 15638241477))) (node (node (lf 918813498284261508) (lf 107215269134371) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816619585683) (lf 1008906378532012060) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297806) (lf 936823494854443016) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 8707628896098669903892) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 12483584058) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 6863008537417445982238) (lf 106115288719541) (lf 106115288719541)) (node (lf 729111) (lf 1062965521542905892) (lf 729111) (lf 729111)) (node (lf 139104664330421) (lf 7231916400593078714404) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579283) (lf 1144046259834699888) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866551) (lf 139650057355316) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389402717) (lf 936836692550746120) (lf 8389402717) (lf 8389402717)) (node (lf 17114734785) (lf 9003074054247129382960) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 9298077831044803428376) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 7600959383852160712768) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 7010555458514021908492) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 918841536568459288) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 1008911876090232860) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 1004399483322499084) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1071946882005975076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283283) (lf 17047249022) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001528610995) (lf 12482723880) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023647) (lf 1004417077522071594) (lf 2023647) (lf 2023647)) (node (lf 2023609) (lf 8707908128071660404772) (lf 2023609) (lf 2023609))) (node (node (lf 88521357582479) (lf 900799095143464976) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115288670369) (lf 138550948364346) (lf 106115288670369) (lf 106115288670369)) (node (lf 1040479) (lf 7674611221371986198536) (lf 1040479) (lf 1040479)) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 1008911880453030032) (lf 7600923328666862616592) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111478853765) (lf 139651802185806) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 720654015100207116) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 3195245) (lf 110511187435657) (lf 110511187435657)) (node (lf 892941) (lf 138546786926620) (lf 892941) (lf 892941)) (node (lf 114912724033677) (lf 7822338331533634011208) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 720657313769357326) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 138549404860444) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508531) (lf 1080980466318344220) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085524113) (lf 1044957718626762766) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 1098976176351641650) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893319) (lf 900825489529700416) (lf 10268893319) (lf 10268893319)) (node (lf 4362510365) (lf 1080969471201902632) (lf 4362510365) (lf 4362510365)) (node (lf 14564270233) (lf 1004407182856798264) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134010) (lf 8781442906086034505770) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682161262724) (lf 837753097467166744) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646665) (lf 9371783757939645825076) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 882793497290637324) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685136) (lf 864790088797028380) (lf 131954281685136) (lf 131954281685136)) (node (lf 61028197556295) (lf 9372026976508780085344) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598604) (lf 828750302298963988) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97317584773257) (lf 1144021518340046878) (lf 97317584773257) (lf 97317584773257)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 129756533358700) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 7674593222366639472676) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715631349909) (lf 927853686511222860) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576148511) (lf 1144046255204073512) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 6272523563778688778248) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 8707691961886615994416) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 131951596797976) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 7600923351756606799930) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 8560036924712169029644) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 878301992559493136) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 900822184887795740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523156041) (lf 1044957718224109576) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788341966) (lf 9002839851673342902292) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1220629) (lf 13423108168) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 9297996769550045495326) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 1004399485067329574) (lf 581655) (lf 581655)) (node (lf 8523800691) (lf 8781442902787499622436) (lf 8523800691) (lf 8523800691))) (node (node (lf 12550627467) (lf 83572547584016) (lf 12550627467) (lf 12550627467)) (node (lf 1144019871287689374) (lf 112162400469046) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6241820701) (lf 6493992579054663139336) (lf 6241820701) (lf 6241820701)) (node (lf 16980517057) (lf 8707718987882426777656) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 128654337392778) (lf 10603446300) (lf 128654337392778) (lf 128654337392778)) (node (lf 8634004080183119200394) (lf 8265060184905422045248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282128667113555558440) (lf 8707655913298387664908) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927828394321764486) (lf 107212987154460) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101716973740197) (lf 918844280247222300) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 950367282910494732) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312604388730732592) (lf 1044926383753330726) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136283269) (lf 900818892459933748) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001260109995) (lf 14227767336) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 1062972119015325738) (lf 2023575) (lf 2023575)) (node (lf 1908953) (lf 7674638259462424887334) (lf 1908953) (lf 1908953))) (node (node (lf 8191075032088930599054) (lf 1080943082922639376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 869299194036617376) (lf 113262583201856) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2089183) (lf 7231916385199915925512) (lf 2089183) (lf 2089183)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 9298059812248247402512) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 139652204838996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 720657313635139596) (lf 1876131) (lf 1876131))) (node (node (lf 900803497552822404) (lf 3441009) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583703081) (lf 12482723868) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629957) (lf 8855365006862502707272) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 828750301896310798) (lf 7584194637) (lf 7584194637))) (node (node (lf 88520417992841) (lf 13087522846) (lf 88520417992841) (lf 88520417992841)) (node (lf 65424767508519) (lf 1135030259721961500) (lf 65424767508519) (lf 65424767508519)) (node (lf 8855446076609906966672) (lf 1062965520469164052) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8255348851) (lf 936853186835775550) (lf 8255348851) (lf 8255348851))) (node (node (lf 10671546503) (lf 954870336271843392) (lf 10671546503) (lf 10671546503)) (node (lf 434205) (lf 1080973869248479272) (lf 434205) (lf 434205)) (node (lf 761883) (lf 1062972120357503038) (lf 761883) (lf 761883)) (node (lf 14020088513050675347548) (lf 8781505956480817807402) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 2483200005) (lf 2483200005)) (node (lf 100066766635142) (lf 954846689523630104) (lf 100066766635142) (lf 100066766635142)) (node (lf 57730333745221) (lf 9298167918430513791028) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 1071944681640542220) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031319406406334308386) (lf 1008905279020367900) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929432590) (lf 122606285029384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574823) (lf 1098966279941685268) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6493974569610265067656) (lf 116561319460904) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339772813353) (lf 112160789856286) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 950352990869733412) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 6789167521225479897124) (lf 16443662517) (lf 16443662517))) (node (node (lf 7969714099905612644488) (lf 1008922877850550356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732417495893935570974) (lf 105565196386356) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1728667) (lf 720654014831771656) (lf 1728667) (lf 1728667)) (node (lf 2089213) (lf 8707746005082144538672) (lf 2089213) (lf 2089213)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 9297978751853001097240) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 9371810782835944980538) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 7231889365801174908940) (lf 1892455) (lf 1892455))) (node (node (lf 9961593089371192508422) (lf 1080971122617221136) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339638579237) (lf 1008908577555300380) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412361) (lf 116009215295500) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 747687708834709540) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46732801155093) (lf 13826023502) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 9298023791147809767454) (lf 12416622745) (lf 12416622745)) (node (lf 1827033) (lf 1004399485335765034) (lf 1827033) (lf 1827033)) (node (lf 2089207) (lf 7674674287159932289060) (lf 2089207) (lf 2089207))) (node (node (lf 34636696838159) (lf 900799095143366672) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592313) (lf 138550679928886) (lf 4362592313) (lf 4362592313)) (node (lf 15101305037) (lf 8707601867903835865096) (lf 15101305037) (lf 15101305037)) (node (lf 1843393) (lf 8707746012778725933118) (lf 1843393) (lf 1843393)))) (node (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 401451) (lf 954849988058529820) (lf 401451) (lf 401451)) (node (lf 59928551661581) (lf 8265069192104676802624) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 8707691942095406694412) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175854093) (lf 100066497314844) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573461) (lf 1080973869248479260) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085573325) (lf 1044957718492545036) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194345) (lf 801734202898137130) (lf 16175194345) (lf 16175194345))) (node (node (lf 7822230218758660702340) (lf 878307492667850806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998013082) (lf 17046683688) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 950360688256548912) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 7674674288259443916838) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 100065222246416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 138551351017536) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 7674647250169005228040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149)))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 9298077826646756917264) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8707529812508821061644) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3424627) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446953) (lf 13825064988) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707854109071898132676) (lf 8855365009061525962828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 7674638246268285353998) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114909770817679) (lf 878307491057238046) (lf 114909770817679) (lf 114909770817679)) (node (lf 93696104730989123407855638) (lf 1144052852273938460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 122606956314666) (lf 942163) (lf 942163)) (node (lf 16443662515) (lf 1062963872007028816) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 1135014321366990912) (lf 1253401) (lf 1253401)) (node (lf 11658900736126495391772) (lf 1135019264605519912) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 1007643) (lf 1062972121565462608) (lf 1007643) (lf 1007643)) (node (lf 16980549853) (lf 8560226092389193351210) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 900803493189976088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 9297996782744185028662) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 6493992581253686394892) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 3473791) (lf 112709673787531) (lf 112709673787531)) (node (lf 100617462112403) (lf 864791188308672540) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858267791) (lf 1004396184519131144) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584176538450182222) (lf 6789140490831622602772) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7674638256168252850312) (lf 12080930868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 31339772715033) (lf 131951999451166) (lf 31339772715033) (lf 31339772715033)) (node (lf 9002984002601856041108) (lf 1004403882979688484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547861) (lf 8707628904894762926116) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161560200) (lf 1080987068958376032) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691372703) (lf 116560312827956) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 7674512142180183867400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089201) (lf 8781587024572645507120) (lf 2089201) (lf 2089201)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 7822284261949826400280) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 9298167921729048674362) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 8781415867995595816972) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431687) (lf 13087473688) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412501) (lf 900825483422728220) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434513) (lf 1004393985764278284) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856716849) (lf 828752502127525924) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371454885892) (lf 16107724912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228341803) (lf 9298239963929923944478) (lf 4228341803) (lf 4228341803)) (node (lf 1728711) (lf 950363986388828202) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 8707718976887310499876) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777367054) (lf 711647908646338576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 113262180548666) (lf 12953575609) (lf 12953575609)) (node (lf 16980353229) (lf 8560036922513145774088) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 8781713142954398154832) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869320014209030) (lf 3162467) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 892971) (lf 98959536488476) (lf 892971) (lf 892971)) (node (lf 100344827939109294114947084) (lf 9298113881832055013440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 8707745985290935238668) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398543) (lf 107215269134364) (lf 44533509398543) (lf 44533509398543)) (node (lf 828761849185206420) (lf 1008918473160097820) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085573265) (lf 1098994316951322636) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175177961) (lf 1044928582776586282) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080579607) (lf 1008913531129298998) (lf 2080579607) (lf 2080579607)) (node (lf 8389140539) (lf 927841584031383592) (lf 8389140539) (lf 8389140539)) (node (lf 15101272277) (lf 950373882396278832) (lf 15101272277) (lf 15101272277)) (node (lf 8523833403) (lf 8560226090190170095654) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863954577) (lf 116557896908816) (lf 123705863954577) (lf 123705863954577)) (node (lf 55531042054213) (lf 139651399532616) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305041) (lf 7674701293364533772296) (lf 15101305041) (lf 15101305041)) (lf 3440913))))))
set_option maxRecDepth 524288 in
private def p25237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfcc29784049013001c6e982831be108f6033823c8fef19942b847ef8cfa1aa23f5c1cf039a00923f4c14b02e11f6e3ed80088fcb193c35447df8cb21b74335441d8d1616fa1a2c3f50936107218bc497090e16fa003c0071be208641a2831704550d1600383451be11f76456882c8e5f06a43f788108e2f16e4252415f8e62057c38ac7e9114d1b3e3e48bc48d7f0fd420e469b80960c0a33dc0670ae118be425860991262292218c06104750e7e456882486c30864027865504590d1632782891c110c5e02382871b6508be33f86810b7d089e10c86530e3e08bc00782cc800f18bc6fc83611b7e0b8c0038226862b0864140822b0c1e184481342818016003411d861904dd089e10c82290502089a003c00704320c5400680150456183c11d431586c2409470183151c1a086418b80470456193c7048dbf0a5e18fc01c83f30f2a1ccc45287e51096101c6e384710252031218bc00704320c5c18490310c9e08ac0058236862f0d8481283151c1a18bc181902f20610c5610c8653045600340238db3051e09f47048de7042b1a0c1374007842a379c18a8db3062e001c7068653043200341154317843209bc341872e862b001c706830d8ca6027e10c809e842b001c706865304320852134c2190455085613e8db3013f011c11540079bba18bc6fc8219068a0c446ff80071c0e1924115804720621c0c1f182a8800f18bc6fc83111bfe084c32d8251000e1e443ca8e090c9e0f8c38386a90cf61a0c6f3880d1b76027c10a88270fbe20ac1c48268800f18bc6fc82510cb618cc1b08dbf000e19bc217830d0e6622843ee88250c5e37e431983611b7e094432d80070cde10bc1868733114a1f94425866b062e0c541888725073e10dc2188e02886f0fd40278655083110c61b08dbf085e0c343178df904a218cc6658cc707e600e421b8431080e154c43487eb10b222f430486971c111826448887f0da6196c31982131996193c355867b0cfa1a0c3068e0b1bce1c5c10a87a90d7e117c259439f86c236fc238839f1c060fcc01c8406873f0d8466483f5009e195420d85db0b0614f2186c52b0a5e380c0adc3f5009e195420d40078c5e37e431983111bfe0c346fb83611b7e086444487df0fee202441c888f11461ccc396852b0a5e182438a8e0307ea013c32a841d08e2001c704869b051e09fc36a8db31bce382c05283650d9d001e2388309093636cc0e88007073e0d6c13e82d11bce006c139400783a200c46fc83d5067a056c3838007017a03cc1564345868a3772406c82f1b8d116e2c1853e868b0d846df862f1bf2409470183f30c7e00e4297902d1c0e196c12888350e661e441a288250fba211444384070cd611c436986930d5a38221a2cdf904a2196c109845b00ae36ec40686d30cd6222c3f28837068a371c1ea811d054d203681182aa8fd31fa4406483584a2196c45187df106a22241a2866b07aa1b4c154502f86c236fc6d981d10c9e380c297872504323324383902ea05b0864324822b008e40b4818c72f1b6540b68128e0306c236fc2978649061a37dc10c82290456011c6d981d1205a00343928cc9205f40bc13e8de6a05f1a0c35482710f420af42a08ac4a05b36cc381872f851e3822186c21306c236fc3178df902861c6418682b9105a1f7445090251c0618fc297872e905f047415643618432012c1b08e090c9e08aa31cc8af105d0d86025862f1bf208641478db3205a0b4c17982fd1bee38343ca82170e3218e4115860f0c221924703872d11421f74412882d2052377481782b706b60d846f380a504e140be1848238a053085c128830d205140b6025902b8432089a814c45b000a0ae2813c23b0953005413744a38952169c25147f98ff221264548848900f1c7c167462f84324094701862f001a009c023804b1b6636fc140822905a60bbc17d8df71c1a085c0a187190a5e07440af88070fba20b415d835b06c209ac6f34281808e36cc00682190c22193c704826f0502379a317d0251c060864113822b05a60be417782fb0c2218bc3278dbf1bee383470481430a5e085c38c87950e6222843ee882d05760d6c1b0826d1bcd409610c804f0caa08aa811c11d1b8d220e34680af04e11f8e3f188830c194086055901f8d1209ba358c5d50afe180a356c6ad0c221ac210ac21500ae08ca077c8b9102903b6076801501dd407605785bea03702ac139c68304e540662f585870a1e180a80bc711055d405612682411ba9404e05280c2a0231a243654ceb99d633b42b8500f8d1609ba7ead00f0dce1b947ea500f9f5a1b847d746858d0a1b1a3c5c78d0f1618b2806cff503ee1a1e0e4802488b7196c11a445588b6156422a46858d0e1a142df500b88d616fc34284caa013163c0de500790e6218e4598862a00b072405850038b92074c2fb9001902622cc439485d88da132a3f6c7ed10b9152e2a8854b0f513ffe2f6842308ca13d42624ffd8f0e1e8a7fdc465093d3fe66ec8ded04a237ca367c68904e51b3636786190d993fde1a888198b2206f21b9c7a9037f206443d88c0836b06fc2ae81b486e30dcc2de83709feb064c0e381f69fe71a7c352862c9fe30e441bd8ad69fdb17a40e08fec9fdf072c0f84fed87523fa27f5c5e30ae6170c2fc4fe9830e076a7f3c5e309e615ec2fe4fe58af617d2053c0a3014e16fa7f1c14b0599) (q (ReplayFast.packedGroup 6 0x437e2bd85f78bc617da86ec01b059d14e62c085db0a7142fe0c681f08f5b179c3d650678bd6419a853c58f217d332e2f88cca9b770d446dd4427843e109a666c5f1199920d610e88348863086c2184cc7843a331a80dc21d2035201e10f8806844f0bd4113500f843a403a42ec5ed10b908b610c822c882b0fd420a441b87ea106a391c5270e4508a610c8228847f086c11f426b843a09aa301c5eb0c0508ee10d823a8473086c11c4237843608da2a0c5230a8114ee291853a8a7f148c29f446f87f211ba20bc3f5082d10661fa8418898b17b4262442d87ee10b2136c21d04d909c610e827084df087413744c78bda131a261c5ed098513262f684c8899717b426547b58bde1ed26fbc8091bed0b3e10f82ce85a3087c16842cd843e0b32164c21f05910b2e10f82ca9fc7087c7f14ff783223fda0fac5f103e907be2f881ee9fdf17c47f741f18be207c20f9c5f103e5161e2c390a6a1430f148504273843a09ca42cc21b10b1220e10e88829feb17c47fa50db8cd23c8a0fbc5f103ed43660ec859d0965435e21184fd08b13f960c1857b0bc606a48318fe48e5f15ec3978feaa1ab1194252472f8e5e21f2869d03d004943462838452a19f06e40de8165212140f62f8903ca19b14bc6c650a78bd6175c2818602916b178c19f90a6912f070482048518dda225c4284843908622d2701c5e31c05432e06c80dd004917e62f185f8a1330d240b69098a19317a40bf81daa18f135c8595073843241ca862c7850f0618b2861c5ab0b7a1e8a860c8ab10a142fe0c681f9011e06da45bc8b90bce22dc3d450bd8efe179c1d887530f5142ee2e4877f03860ecc6eecddd0a8e15141b950b98256127a826c6e909621a4482650578be2108c27e9056a0ff161483f50b781820092299c51d0a6542d622f847e8fff214445587fea1671084220509b8ba2426a44bc8ab112d41ae2c1906a86770cec14f83dca1630864180422b860208ac18147e7801221bc3f350af8b920704834c5e920d141fe3a3907ea15b073c80fc21d203d42ae0bf81a68a7b148c2ee853c9fd30af4180487b8bd20ed47f448658a3a053c29a422b809608aa421c87b10c92006421880090af22e442b50a98f0e411210ac03d018506ae10e8214834706ac2a381a2a0d7148c83545398a4614e2664c5231991226644d8898a14f060c83250218ebe408482c506b8e7641aa842c577210941fe29185dd20fd42960c685f103f207bc0de81b901b242927fccf7104ce3fe2852c1632121428e2ef87a2a0431e241e381cb204242821b9c5e706e542862f88199039607da84fc56d0ad60cb284ec5dd0f45426e05b81d2a10711942df432b8bc6171c3bc908286530ca42b7832a86e70dcc0ed50998322425e2c281b8a12b16a42d583749c0f17c47035093811e4022848c08901060092418c8b91061219e45c88670aa520fe41f83dca11f167c706453d8b0a14f2846c2d91dbd21064218840a11722fc42dc89b10b5422634980b708fd421e03881a8a10b05540d350418bd20ed482050838f5240dc2fc5021a0420dda840c5f107923fba83fc16d0a7941f615e83028beb15e427685f4a0f7149c2df5079814e009283bc54f034941d603881a4a0e71924114506d8be241b2820c77920823fa2838c57909de17da837c5670ade41b61dd8feea0d7177429e4e038b92380a834ce0302fe21f40ed881b9086206a833c5d70a16180a419c8ab106541962e4857b1c06069c831c875101f22ac40750618eb21d543165041837e383240ad0411029417e022817120bb006c065505b8c8a19e222dc52308b541662f7878907921ed282bc0e10989415629185db0a79414e291853c8a73102429c505189f61194250504f8c8a1aa2826c45d094d412e291853890f321ec43c488b8cfa1bc4445442782960b2204dc197084e15c204cc0990016026a824c6b30dd9411e15e8370a08b0af41ba50438b2206e26eec5e71bb9410645c8870a07f17c41df819903e137762fc88711172205445b8ddc9b7716446dd503d839203640f7483f90f221ec41f50278b86409a81dc7791fd640e6706903790e240d645c88b6a0670af419650318eb60664817c2bd06960cb2816c5e70ea60eac3d4502782ae37e2811c8711fd538362f38753076a1ea2703c3c503323fba701c57b0bf122c645988b09bff02dc3498e349ba716441ac8dd29bf314742b98535200e3faa6eec1db0aa21ea26e9c1fb031a06e26ddc1910371204e4598812999b06347f746b18bd61ac2665c1c903e133262ed84090a75331e052901e8ccb1a24364423d8436199411e47f78eb21fda452c6210c4a053416748918c4a186402e823a911f0114065488b8c8a1aaa066c0ad0b7d0326064800d0199221e2c685708953198c34484a9047d21fe341826c85ef087c17b48598cbe10c217bc14b05ee201a41bc6fb07c60aba41ac0ab04dd20260038dd310120a3470448258b7e029c24480ca9013001c6e98825106e20241b68834906f20940038dd306de20d2404ccc9199a202441688371b652136437884c906f001c1458dd29013202410f8cc9199a20dc341826f015e16fc38387a10d5920e61cf881c906f001c6e9883584f2379a417c0cb105b122c24e85be9057052c0228170904b087c0038dd3051609e41468db31bce3824139c0a504e520462138024901b) (ReplayFast.packedGroup 6 0x390a72cce5905163cea902c30702960b42901d20304fa0a2c79f52039cba09e47235201822604b426251ff801a006c0b951fd8016005c0b951fb835a02427a2cf4505060a247af4f459e8a0a347d851f98c9e09a28fbc80110f947d60fd81f0a3e702dc08651f18ca608a28f7ce2504f238828f6c047205547ae0539106a3d3094c79551e7a09605e28f2c64f0451478e0268024a3c308948efc5930bed47762e284e70bed476e07280e3004947660258540a3af012c027853aa3ab187431186ca9d2b3a548b4d1690bf130ce34a8697186546568ca8872a3a7171c2fb459b8b3612c28e8c1cb041121ee2d485ab06ed06fe1da81bf10f5473e3fb823ea39b11b40124cc98b0233228e5c58108b1472602280490a75432e8db90caa21f0ddc8878370a197432c343d1b703ea07cc0cb8686a38f011c8c651c5814203aa6fccdf92109470e26d918ea3831dfc8c751bf8b72127a8dec1cb03e5458e2ae856d08ad43868b190e0a37705fc8bc40df8856037c26251b98ea60caa8dbc1c7032607c2395c72b10d943ae2e190eaa36b0b7418f51b3832641b28d8c1c70b7d46be22f8224a35b1e1c1ba51ab8e420b32872c19721c946a61cd8c14a34f01ac22951a58c421aaa8d1d1a3050609e41458e50a347468c71f827d1e69468e13b82871c794686739827d1f21467e025919d8ca608b28cdd19b165e0ecc5e4519b87620ed459851998f5a40dc2fb51978b9614d28cac85308fd46462e185732321464e2e184f3231d46463a9918f916e17da8c6c64f0459069e0c181a6a3170ff42995189876a2f4a8c3c375201e0dc28c2c00d04dd3a562cb859506e536de7078db702023a528c1c4f30bf546062e481c1050e074a19cc153067145fe3518ffaa2fb0ee415e9094916f22dc43841a380de068a0bdc5df0d46127a0bac17b001e05d28bdc4e9016e21ba8bcc155110145de2c6867708a145d602380c2a2e70efc81850ad857a1e248ab875f06e242b43da47e58d061f928b8c75b069e40cc15e877506060c04025916f8c9209a219cc339034d45b6052826ea2d73fac8b4d08f10e1459e1fc85bea2cb170c2fb46c58d8a130a8b1c8151fd506fe0df87aca2c3199c376515f8d1a02bc13750338aba156c1dc9032a153072c854515d838a0ecc3bf8ddca2b7011c11651598c1a21342015157857a1e241ba511981aa446411251558b3a11fa8a9c0d503b14546134800b0475453e03788a8a29b193420c487b838221ea216c42d0ae1452e3a985531179400680085f89d37035474d51498142030a8a3c7890f6945160c881bca28713f48a0c423098544fe81e8884a27b166c23f513b90f217ea89cc049082d44de2b781b8a26b16ec25251338092194420d513188423f92897c5c30ae613841fe90e8a25b037c01250eba1d614d2895c41b0c9a12927fdc4f91ff544a62ac856d0375412606780fb2092132a893c6550d7d44962b781bca247216c43b5121831a06f288fc4d11fc944761d781c521c1446e35c84b5044a153c88cc59d03b1445e2118516a0c719f43554df9a0c637e288ac0b708f5444e35987a6a223012420c510f8e423f8a421c8430f2d10fe860843ea0ef110c220852f20ed055e2e681570e5614d2886c5b9094d10362c0873f081a412a885c75f07961ed2884c85b102d219639288648ba31de43d3447b8ba2204c42981d30b3a11ea883c045018544163ae82c10e45440e2cd87a6818f029c063508f81de40d4847887a88d711ac36084c2a2030dbc2df50ff874243f60e581f6a1f702ac80f50f98846131287bc469094143d62ae81f6a1e7192c35450f188ce16fa44fc19b113d401e0bf81c103b114c68038530a1df17242fc81c121db21c407781d8a1d7218c43985f8a1d314cc43188730bed1fb625886e90fda2272873c14903dd43960c98024a1b31de43d450cf8d261baa838c57b057122ce45984569da30ff4768506588ca130a826c421096940562ce84b2a01b1f9c306500b8c8e1062801c0a501953f9622f84b09bf3172486f48b9857a0ca2459c56b0ee922be23284c4915b120c2df48ab8eb61dd2454c33f1fc9228e01f80430a75017e02f857088231044825489f832a009244dc5830ed2113482548938bca4132446c5e521b122162c290ce9103178c832487f8be24032437c5e3200521b62e18df890d717b480547af8bc641c204dc5f1013517f610d887e8bd3087443f44a9843a12a215dc24b20290a0610e828083bb17a40ee42b98bc617f210bc21705710ade10b82b6856b085c15d4233842e0ad2109c2130465100e1f98402880b0fcc202440787e6101a259c5e5096514d628e85348a63147429845fb8bc617ea3d4c5e70f5107662f481d883bf17a40ef47ab8bce1eaa3d3c5e70f4d12e62f387ae896f179425c44b58bca12da258c5e5096108962f284b484230844112400991520022402c8af100921a645788a2908f22bc423481f915e207a42ac89b10a91c6e455871a8aa722ac2a948039166200a3f0c8b30fc1214e45988528b4322e42d041459172051241ec83d1119213e41e884e8fe721bc3f9480b9126202a3edc8ad0fb51c6e44f871a8c1b22143064805910218322d0c86b0b41200e43685a08aa721a42a94145900605123f0c805028900263f08008a1c7196c11ac213046917d62f185f4a1c3061c0edc5e903b5))) (q (q (ReplayFast.packedGroup 6 0x4bc6bc82f324aa0de418a925c9723192466f49f1a4be2e4495580cf07aa27c467982190c9e48e437f8cdf24ce35e4179822aa473193c66f85670aae35e417e87749af317ac2b485f10aae48e267ed2670ee933ce92f8b9119d233cc1438d7899e72e4467483db051634f24f8cce907aa27c46784ce999d20f6c67349f193e2499467e8cf313e249942b385ef0bd615a42f8855724760bd417e832f079a082c4f1927c99fb27c493285eb0ad217c42ab9263064e33cc67e871302624ac491dc5670aae1dd267ec5ef0be2278c1e74cf38e16192409d8cdf808209a24f1c5af0b620de44f1925c97234aac1ea85b10b5e2e4466f929724aa0de492e831506021e74678c28b255d337e1ea85ef0bd61f64952870d07aa499409792b31966331693f8cc51a7d32ce1c98b74972317b42b285ef0bd6155c6748cdf0fb24a8c37d870d19e633f467b84ad24ca04bc659845904ce10ec5c84cdf99be33c466e828d254e33ea678d265026a33cc0978cb30bda15942b3855724761e743ba86f119fa40942568cf108a610d45c84cdf99d249940978cb304b6093c66e8cdf062a27ca955d2ab19da0f5c67452aba55649b49558d8f9af60f6c6c74d939b262082955c3d5255649926c9c7f300ed3316662825f1b254ad630c86aaa56717ac2b485f10aae4ac2955c135025e0f542f585690be2155c14592ab255a4abc958c2fd24714abe1478d48a55b16bc2d187a325494aae2d685a30e0e09f495683d71a824aac6b052ad8b5a168c6ae8d3f25574844954d0250941497e66c925f07aa0a3c69892a78e0e0aa2930c28b1a35497e1ea85ef0be23494930925ea54b159c2f785eb0aae1f643868774a54717bc2f587110fb14a8638182b0a52b4a5466782571a894a5612c9294a53f117c3bc921a9aa3354494f8d3d04b6330a94fc26104aa32e26a8cd791a7e095c6624d4f9aa235e46a782511b091bde08b92648de31bc437b89f09aa34a7c6a8824d1b254a7e12482631aa54a7669e8cc304be3612934c0d51a01315e2f785f124d24a745a68b5998ae2d6294ed2690bde17c45a48c49187b0ecc61e529b80ba08fa94cc5670ad20cc41979297a4d627ca94ac26519714a4e9268d28981b1ae4606529187c2347a65acd0b1a06097412d8d0f24ee32d2947c6b9153d49062b3856924814a360308236a49b4934599525b8be217bc9304b338bde17c45fc925b208a2cca945c3ed1a512cce9458b3307562cba945c3ad076a2f2a926c5ef0be249345f483ad166149362f785f1074a0e9c5a1519b8bde17c48cd8b43249a2f62944cbe9250f0e2c554528594de2aa48ae8a96a5072a8c1c58be2a50317ac2f8820aa08b16c42d79044a4ff49fc133825b1a8949fe667825d197149f63898131037549ee02e823aa4f3017411b527780ba49d632f823aa4e749cc93a8d3504b2354a93ac24d04823512939cd3d1b0a091c6a752718bda17bc5bb926f8d722db241cc83924a149b61ec83d71af149ae2f785f106ca0f3a634c57918d149a62f89269168f0eb41d583a7168d49a62f785f116860ea45ec52678bde17ac3ce87d8a4cb17ac2f8820ca4c717bc2f883d0a4c30d2c1e84d259a460f6c692525f9a460f64694525d8b6216bc2b385ef0ad217c41ba832f07a1365611d80190c59362e6c583db1b292d361da83b11699496e2f785f124b32f6c59983b317f1084e02a821298af0ebc62b52578bda17c408c80eca4ab17bc2f883ce93e316bc2f785eb0b4627c43ec52538bda17bc366525180ae084a4f9c5ef0be227cc1e8524f96ca2c841da8b76a49b0ebc5f4524b8bde17c45b38b7707662c82924c5ed0bde1bec3665247822603b232ec3490415084e32e82128de317b42f786f10d9927ce4f983cea48b10ec5b5519b8be2466a921c5ed0be22cc45ef80d513f1278e2f685ef0d12278a920c347066148fe0e085c903a548f61ab820aa47716bc2f585690be2168c2ab87a305f60bf41f692398376082a91bc87122c927ce2d885af13e545962b9916493e70af41bc48b78ef222dc2fd49f18e7a1e8a4f1c6630da1277e4ef89f313da278c4f5903b13e148d62f685f1015601840785231a462364c6bc82591a7d48ce7fa83e503dd48c69188d8504ba34f2918c25504c635123fcc3010a6e0bfa05ec03508061fe405e47cf8c9e48443e786aea45f1a0c41a522d80f648ae42787f49d9748ac76582e91ea548ae16d82d91d7d22060a983411101162e2c5820520cd325e21084d70965324e64b8c9309ae327a646c4e71919324626984d91921323626d84ed1919325e26884e1192d48a633e86a6a44f160c2ee873b20951b0e36184290985489620f86b30995113622686470086106a459c58d1165488e2bc84d70bed02a60a480a9004948862bc91d2a43f15e415c521d83320efc0fe81f4a437136c35c92190f4e15142a685f7224612c290cc8bf1182216c43c84b10a8617da90bc585011205ac0db52158af213b48c744198086191c2268418a4273f4c7d586e31fa14846341864f0d55483e02380caa41b048c09884a09bab48347ac8f31049e3752906d20d0486096c6ef520d9bf609147bc51e9913221da6eccdd904b209341328dca9bb347a412f82471bb147a68f48dcea417482c13b82831e79482e7a582791f1548269048e6d05063912904c28b050e3d2a903c27d04f2) (ReplayFast.packedGroup 6 0x76e2a881da82f714340bd4b6b84420a34901436986d216fa4d7c75f16d5269627c817a9347133465b817b1346134427089a4934726bc26b89a282f70fd41fc817a90ab215443b4cbb87ea0fdc047858f08a532e66ec8df31e9609147b84cb787ea0fdc8bb4cb58b0614ea659c5910a4a0fdc3ad8b6b832215c2599c3592085290e05282709087036c23684c48b9b1734421853493e713ac86749e78a6e106a4f1c6950dd52246701903721791c0e2fd881503b91bde2ca859f20d109d613a86f124fe02940d585ea8de31bc413b82831a711bc669e82791aad17ae2f58283051a36222f5cd3d051235221a2c0490c9a0d12160c275058249fc2f58d3d04f20a346ab8b831b1117ae13a82c124fe0a0c13b82891a722e0c6a442c185821bc42f582690c2209d413780a524ce0c922f5c6f104ea17ac2f88047247a0c92378c2750de209a4023804b008235e4192cd23050e3362160c325058209a4378c6530c9248ea160c325009601046bc82c0864b16c42d782ef06f21bc492683248de316bc17785b106f217bc2f8834b07990b0668f827d05810c962d885af1ac20ddc6a0827d19d90b0668f827f04f2346c66c8d8f1a610436035810c84eb09d42d885af064a0e841bb924d23360d1c92086f10436159c2b4832d0582492c37b8cb50e06357469c825b1486097465f8d6b112248e2381c5b10b5e0e841bb924b24921c0c13c835f04fa490c0928cdc8e07331413c85ed0bde352c13f835f1a922fa45ef87030d722f9237bc2750b6216bc19283a106ee49348cd83472482159c2b4832d0aae197417a87748de3495c92586f108622164307826919891bc62f685f101e3002c00680f084eb0c943788275064a278c4f983e113ce1bdc68049e784fa33624f1c5ed0be23434076811d1a511bc66b0929113e509d619292490de2278c25682750d722ccc38387111b3e09fc6b34275864a09d42d885af0aca159c2f785690aae279c5fc4b33864a09d42d885af0aca159c2b4855717ea279e1f183771ac209f46a08cea93c709d42f68bef07c64a2a4b0c96112c618b2378c3251b3227cc1f08d328cbb197c3249150864b0c9432e868304de00348fc80a507da496a32ec32507da34c4378828f19b217f605280471a1609ba1e8c2f306e90c9619283d104ea2ccc69443d1855249940948275064a2da41e8831513c617f4341904504de005411b43d1864a16c42d782a7025204bc1e883db06ea0bbc1798d7887b709ac136800d1a150f464f1870313cd0c962f785eb0be20f6c1f083cf07a249ac192865d24b90c961ed83e124d617c42f783cf04ea0c541929265025204bc4f182a916d21c0c66243db87b60c5437883db062a1a0c13780a524b5278e6788cdd051a33ea1edc5ef0be20f8c1e7926b07b51bde2f685f1248d0f6e2f785f107a20d2c92e427584ea0f6c69283d5254e09d41ed8d250dee0f54956830d0de334c41468d1a87b70f5493286f7024604ac5b582751b02044468483db1b1612b43788d5113e235ea378c5ed07222a221edc27516d633a468183d513c61bc467e836524760bd45218d3f07b634f262bc21f043a0de25c1c0a503552dae37b81291b21290e13c828d1add0a1669182831a3509d613a86f707aa0a1409482a6850b09d437b83d5050a04941534285850a09d437b83d50aca155c15482a7025a044c62b8a430e1a116438386fb17062dac6a28cb9248a350a5b5c5650aae1164169863d1a5632dc0168211103a0e7c5b5843b1aa6343c9288da4970715942ab84591b46367c9228cd094871c344f3c9e71a6a35141298cb893cf279c65d8247199d279e122825f1aa50a1668183d50b6216bc2f785f106960f4411c82370c320054137837684eb1bdc2b2855717060d5c1a58cb30ee2290c3e48275007a017404b8091047e049c30786190cc61144389849b0d5d09d6659835706961dc45218b8318ae0f542b285572502348c14282751a5a32dc14c8705246a34ac22c813f0876279a659cb8318ae0d2c93c8771252a4a725d3c61904dd0c962d885af0bde17c4192837497072e0c1a58d0307aa16c42d785ef0be21dc493982ef252d2e0e1a5835714861f246594a438bde17ac2f8923105362e0c5218ba716522ebc0c1857b075a1d4c74a523187aa4a046914d0387aa17bc2f883cf1a05365e00880ca9b230f549324d819b020f6c6c84cfd8ace155c3798cfc9af748c402382690ca648ea681c6f71a0635066bd8d9704e6358413c8d411b1f011c8fc4d7b84fe0a346b08d41014a09c40238d0b8c2209a2681c3d5249933ce2b9916899d349b46c7427584ea346a669c0a504d509d669182751a3d27c6324809e850b346c69882851a451bde4f8927d19a634246748cd324be49f41ea86f724da0a1c6bd46f78b6216bc2f785f124fe1bdc92a8d7899d3334c93e8ce899a7497c93e89f107aa499408e8cd31a160f5c1458d0d19e6340a92ac2f324aa0de491a929907a1342668583db1a11496e9308cd898af496c1ea85b10b5e17ac2f882ef06ea4a4c62b923d1a514a4e1ea925b0b5e16c417783750bd617c41a4820b2525496e1ea925a864b0c941e852a58cbe08e2951c71905694a5e1e88374a4ff49fc673828319b949fe14582871a7927c64f8927da4be0f54933c5eb0be248f2931c01504dd48e632f86451b2933ce2d885af24ca)) (q (ReplayFast.packedGroup 6 0x14e265fc2a10cd2042c22080cf0d83107c2a6911309951a760ec80d5181d19460e2903501de1dfc65f44f9875a1ae492e446b88ca1e1c62b86a309f21b0434e87a30ca211aa7e8c1872275165e06a84dd111a0ae42cb85930a8607748848fd0a4d702ac451485f8a8e217a933c5970bf5217e06a885f0449446606a84dd111a17ec1d088710f6a03bc42b86b322313f568478fd4a4cb053c436526189ba40522a5c1dd03be167c2a5488d89ba17ec80a88708f5f1c2c37f84a28967137406a85790f5e108443884b310ae223292fc4db0bf5497607790350f561eb42cf81daa4b7194c3a54d258cd234927eac8710bf5205640a85fa9727052c7ea49eb93d601c45c94e9f85ca1e5a709ce1302023a7a92bc5290a4e0b32920c55f0989459e3d6854d0b35367e21c8d2498f311946cf4c6da2ce31e4636516789da49023c6c06f0f191bde279914e86e715ec0bf83b50ea645a437b859706e544ee3a98372a0ab160c82a50658cee115261ed13b118122a603a88a88f1b0cfc0d4460d8e4e1ca430646c18f1a1b0461e501590ae03bc06a81df03ba153c80a4c3d8bda119427c8c3d20c9364627e8d90816311a405851178a4a459a633d11710e1282e50584dd18cd495692a8a0b09e631b2507c4ef09ae283a92ac4ef09da284a620c21f1881493623284c6a48f202c425508388ca30f4265507b88ca13e42524ffb80d606ea350c5ed2105104e209853a8d3b17b423284f90d863fec350869d20f5446e06a911aa233491c88c524b908e222288cc4dd2231492606a9119248f153c25a47e38fc620ea922c46509ea45028efc071021512ce40b80ef10b621c48ef84b288d717b4361907a881713e423286c30bda108c235907b0d42102c7fd507b8c5a1e2c83d524383b244642cb885710e2437a650ca1f09ba32828f0c81701de216c43891e08d8b1404362443f89ae10fc9114c7989da31e2800c5c9200248fa920c4db18cd41e62b1818f20f148f60268452a4772edc892c38317b5156e2ad9124a4731ae4571453582aa14d291ac0a7019548ce82985410b0210da918c4ed09ce319263cc4d718f11afe32686bea43f052c025817893cf01344f3521389da484a90ac4ed0571484e438921ea23f108490f887110ae447a907c1870752077a028c58f02d60142199c21f04360cca5a3c3ad168d481e8f486eca40b0a7c54551fb843e08741b8509d8e8e42728fac0df0fd54736326864b20954726022817290bf217c40d81d8915f13ec45751a58c321aa28cfc6250d5141a62e3906896072c4457c83fd160544ae89584a0a3371434251518b8c2a00928bbc38b1491180e23284fb094914262eb85090c05228e03080e680a3103c45191c923ae0142898c4cf226130f62af85be887f10fc43a40a18142050225ec4bd0ae11d7e1da8c3c878f1d7c1e39146882b193420a5157a28e331c1bb5151853635ba89ec68d08dd44de359914690230fdc40847fd8ffa042a31cc69708fd0ad64138639056944b61748f5ca24f08fc21486630995337630e83f70c460fe466e46f989961be4262475d86620ca43ae82ce93a3290403989d0a22f40d43d650f9809e449a874c04b0459433e025918ca153481418050378c22184c3c7503382960b3a80ec237047201943fb500b9f8e0a0c7b54fdd8d2e0a7405c8e6e8903184c8d2447d88fa164c240444b8896402a25dc4bb0b7d3f5602581768e3b1c743c74fd181aa12ca7bfc05901213d1e7898eb30342372274ac65100921afa72cc5570b7d3766325864d0a8136961c28b889b4748643d640db81b644b26cfc42b0995366622b911708a936563bc918e9b23108c421453189c20ff429885f69b17131c26584230a3536262f78789203a0dda620c21905fd0216042845496a3194c3d14b4787520e946204907968e241c5a845958b2a44f26c0c0a5004935ee7a682791f1935e61fb85250ae135be34b86ea9ad739cc2978e1a96973d1c1468fb69443156c89b491b843e086c1974907874a2d2a47cc4eb09ce134c51048f7920e2424012408191f223dc012407f80fe000404049199232246c012492b925624b40124d6789fa43e2565c3a707462b2a6b0c4ff0c0615642ae84c50b7607ba2e5c5cb23152d2e1d183a71695357610d8d949aa717248b44d519faa484a19cc1830671352e34186aa969b0eac5a64d49a4e22dca649cc8d1925324626d8c909a8b00fc8fd47cf8d061f3a3f0c19324651c6e1e391568a4314843f041458a42051228fc51f0e3534262f78d0893cf19444f34d438ef240b26a0c18d23e934fe052920e9a7b01048154d39815609aa69ac347206534c61e290a882af15dc0ab4d2d8ae6170c8744d23831a348a695c2fd233d166e35c859b0f5534a63bc83ad1bb9132626484c708564732692c5f509da21dc44c86ee9a4707ec8364d1f89ae1084258485589d2120442a91649a37072c2f887870bbe16fa687c1cb03dd34360fc818d037a40f48484d0b88be325a684c52507ee16443ab85709a071dfc90d4cfd9f4209dc7de45d58ea648522bfc57f0baa412a674c3f90c460fdc30e84ff19d133ee2838cba99e33f447dd82491efd33b63bf8779131933ae7ed8fbb0db23f72674c6c90985337636484ca99b3257c668c6b912cd32e62888cba8577376465c82bb1e62095c6ef4ccfa40e396265fc3b30f52) (ReplayFast.packedGroup 6 0x57434c9246842f1614825400384fe4a8c3488ed9173210bc7498efb00063be4972804725e240ac17c8ea880071a449518ed9173210bc7498efb0c764acc78292e5008e27c4172879504d240ac77f860f25e23aa41798ef70e321cb445088a7073e1f7442690291dd64bd42018003005e085c6e1830925354bd63488e931df64b941448ef508e211cc41c8efca5e300e497852b38ca609a4766c04725c9203601c880c9d274a8c8128ed897334a8c76c869117323bfc4f892e497333b346e192a31db2409477d802f0c764acc348843925ea012c695902b1e0a0be49728ef90f2a099c7498b990f9a4bde3e482b0a5eb3b346e192a31db2409477d8439005e1a4475492f125c94bce2ed91d8a5e3409477d863b008e0c348158f0505a614bc406884b0c121e543994ecd9d9a4ace1448ef49d9b4a8c76c80410d224b940928ecca5471a44976522d802a030a766cecd01853a4e0798113025a3a4c77e8053245a4aca427c14325451fd642787f500f94b969728e2504fe38d2977ced904fe3b92976c28d04f23c02975c27d05163b623a5c6210e954ba6025826895fb2bf405c89fea5cf09f477f52e5851e09f478052e381924b8c14382771c494b8e0648ef504fa389a0afc52f0072050c38c82df02bd205e1d6925c896b206c461881710b6035435c84b4a3b3013c8ec47db841e08340c690fc8c1743942b8452187e618fc201884510961824396860b0e3214843ed5009a01245928e0c7532381440e8818d1ea5c3055429952df875a42ba633cc671c050606029818103494b760fe83eea5b7072c2df510186da440229ac5cf0a6941563a19054a5b30a441f741d38b9e05540e94d298bba16fa3fdc1c11a51035e2c883570375002600487fb01ad4b5e0c681f91a1d4a062ef9082a277164489d51f7a3ee17ea933c65325020dc443d82f50e3e0d8493344478ae2111c0de52d5843e086c19451e18c6a47827ccc1cb0f120f241bb46078c0e08d26f3cf990872379a204c5db0812127a821c18b02c6410a969cd0913414b464418683019a09c2967c0f5034911e629382ce887b11e436a843ca59b06340f749e5a59a2e3c14e89e4a59b0a5414b8a12935f389c07a8dc48bdf17bc4d751a5831e017a83cc60f23490d8e1b18319179112ee0c5907883db07b425d5031878a40c2443c6790eb6221a965c129022607ba964c0e12439439e0c681bd1a1a0464873512d87760efc1684ebf9d7e0bb489652c785d63d4a962c2dd1eb94b0e5f183871545492e0158633087214bc202924b0cdd4b061a7875b06594afe2bd832aa57b139c2fd52bb9b763fdc01f8178a573183c32f874b0ee94ade94c81f4a05f1d6c817515980ce08ea821c3572085402693988709d6f063c0439008887f15e4210843e9bb30fcc8ac4a6394c63b7c146827905163c4c77c8b831c55298e6ec8eaf03a238ac0238a629bb3012c531c2690c22193c789827f051e3be48b68e2a942b37642a090530936160488849eb93d63abc1728eb693d70b8c1768f148c5f18fc31749d193a227ac03a806f142927464e88a628c8f191c20d52b388e610d4201462f8a5e20343178732907304b40644211907208427aac0c3014607ba766c015001a025216ccf5505d20bac16c8ecc9eab4acc16d82ed1ea94ace75e82dd1d85024600a800d0121480e901828f04fe38f210bc719042d4ac631b8210a55f090c10841a7867a069a843c57d210d21862c78811004a021c22945cb90c2172a87bc18d037a343408d854f838e07ba27fc4ff0a9d1cc60c781f901ba07ba38ac08f0b1e176c2048cc90a0e01442298165102202fc87b415d828614bc38c815d0e2a1cc2923c15d248e101a956d2ad1b32146a956c58d0b12146a955c6b924e54a9e2e185c50b922bf2876c1c121da17ea94ec5c9247e204c43985fa8e070704381519588be134434991950bf540660ff9018a457150c8fbd1f7021101fe31a843900fe48ac20152998b220d6494bc1bd0372016401f80a8a31708648c5822ca52b192411652938a52148c0bc529181820502945c18d207a07bc09f81c721214a0617e90e89c8f02ac1384e3f9c8e38fa93ec1cb0f12416487d83769f9b1a2c1384f5d9eba3d541708fcc9ebb0b5416c8f5c9eeb0acc19b8f74a4e7215c81a84b48df343ec3448663203e1b44332846d0df149c6341867f06ed49b680f80150475499e65a874aa4ab0bec8ce409780ba025a8efcf431eb209347964e4785060a341458e6e9c7f391c144828f1c7d391e7a682871c8d422e3fb842c86431d4c1904d618d1609b242fc18d03f640222a1c5c509d217ea258c895113a215c43c85fb0572164c2a184b08a9313bc8ef44af8a9212bc40144b5896a08942a691028a9f03846b081ff0b4e16ac262856d03dd12de1a6909283bf137480a887124ce217a0eec1df03ba153c2a8859d0b3e12dc84584b8a493188416751e18872100a767c0f324aa31ac2788c829d7f3b3c1758ebea2770d5c852d0a5038e3432889c307204a14fa2a5c3ad0a95246e0c8875b06a2246a2a5d03501de152a80ac85701de49225a3c81723c2216c2a184b490bf17ec15c859310bd1cfe26e8597a02a21c42cb44118e7e160c2084907968e241a6b0c1ff1ac1172e2ba85ca8fc3071c3f050778afa41da824c0fd209134a62e38d288d1f119c34751098e76)))) (q (q (ReplayFast.packedGroup 6 0xb3c5ea88cf09be165c0dc8918859f0d6431380230c3a00640c88cb30eb636ec11d832f059e0bcc13a462b8c56255c7ba9145229624263ea895e92070fd40098023003e006449292271255217e8a2895c8ba7431c48585d30b9e26da315c95722ce21c431584db1206459442f462b8c5645148c389c29207459c438925f12ad18ae8b38871228a255c7ba914b06b2080c2c889c109b6459442f85f51a0618ac22f8903032222dc849892121762402481c97919f625ea42fc5c721cd18ae85e84db22ca1ae431585f52432117c42f890912061c54480485f86b242ec1c59191011e33ec42f87cd16b946461fa89a7244e26aa4e0c90b0f9a27028c3c9571eea45143e1914aa2cf255c8c39166a18f171c8635187a06a164485e8fe70766251445b8916a2ff24543e6838b1399459e8a289571eea452c3e687c3139a0e2c48a514b87ea26648a5899f244e265c2e19167132233ec65c8993133a117c68187b71341459e4cc83f52296267c91389970b8645fc0779035230e459c48f51878b2222dc0c68977217a4b4a8bfc99909ae48dc4cb5167a23a45744bb819125a5452e1c588fea0cf07fc83351459eea445e3eb894c93830e2c4e050f7874e3f9a873c5c91eed239691185fb11ca133426d8cb711d1431e2e485c31eed34260c68d089347255c26b84cd134632dc4d550ad87ea26e491389c4a12f144465b508d8306452c85e4fe78efe1ae43d54fc987ea26f491389cc936f0fd44db4fab8d723ad24dbc9c1244e26da7bbc3f50026008c00f801911ee489c4884f7586fa23d277bc74302e130463c38c109d53160c3ad8d789a1b160c3a1853e99e31d5c82c87bf23a933b63a18a48982317c40e59116966747541e34a498b0a3f224b2d2ed25dd22de3ad85f1033235e22d7c5b50b5e15c23bdc579218d168621883308117030404581408a8f1774825433782560322159c22f209d06e61f285a10fae0eec94185a10faa06e41dd83bf07860e8445b928707420f0c1df83bb03721f542d088b712ca16841d083c3077e0eec0dc87d5116e0acc1c589d2856716841d083c3077e0eec0dc87d5116e1dec2e384f307162a545248753217a4afc8c788bd1456151c419818d166605b45498a7d05660cdc18f48b78b8e27e45e48be917ca13cc3a988b68b4316843eb81b907760efc1e18c110f9a2f9c60d8c2314062f5c85e88c110f23f9c528818d166605b45538383178930463ea8c108b431f542d08c118f9a307a2d0c3c30b422e663e68c228b4306e41dd83bf074216843e68be714062f5c60a877f0ea615cc8c94a499542464454a496587162a924adc0f71b5525561a98942929f0e2c611494382da425a498c38b183506e60dc83bb0fae2f8c498838b154524c60dc85a18fae1f3460d452b8fa2307a213cbe907062f1a0dcc7cd084e06e41dd83c30a5629445f38c2311222a9a295c1b9077614ac524838b145514ae1e183bb251215ec21383a1237108ae858822a884f0efc21384ff8f9a2f5a213c3bf07762f241c58a948373109c1a98955031a07f484981b907760efc1e183a109fe25944a18947129e23cc3a9877f0aea173c8c784ff0fae256a27fc1fd031a2ccc0a7842706a6255484981b907760efc1e183a1227625144a4896712a223d43a9877f0aea173c8c7895d09fe162c3e885a112ad109e0dc852b031a07f41dd83bf07860e8449883590b222ccc4aa81bd084e02246088ced21ee1f5c5cc8a9507062eca5cccb9915262f045e385cf0ae647025cccb99070629f2676c02302f130460c681bd24f202245e48949176a2d9c87b90e7066e3aa47d58f77252a09346784931804200440dc852b031a07f40bc8b3283730f7c60881fd031a40f41dd83bf07860e844aa8ced0af206e45e98c1717c21d4c3bf918f0b922a820dcc95503fa063481e83bb077e17c429192170b0a06e40de901d02da05942138083231634344428943128e24c449f8b991eea0acc19b81331ded34364a488f507062502676d093129e25444428bfa982307f40c6903d07761f5c4ad895d17c630444428aa306a60e0c5e045a18b9e14742f2894912ce254c67681c30b41255684681fd031a424c686908b12aa0eec85684d717be2a7c1c1913b177942b61dd8bdd070e2a6a4aac94f09ae2552686c4cd031a07f41dd80e103de16ec0e384c50ab20fdc6868947070e23ca846c4cd03fa423427f80e112b625741f1928aa11b06340fe90930fae2ff460584d90faa3062845c95109ae255a83ad18704de1884166505d8bbe1a8282ac4db0d724022814c2431f59408e2dd849e888f111c3ba4fc982da14fa7b7c34d2289205e40b90229eaf0ef48564f5382da4152797d03510ae1ae426f916683bb1ae425a80d503b9172e022905d02e5168622f85a10b953c162be90749df7475c8ce4ef983d203b233dc67b21153bde7a982411f4d3bbe29491b09dd7177c8bf4ed79dde097476b4ea99d523eac7bb82411ead3aa67548f4904923cba754c24304aa3dba3b0d08d1e150cb630d8761059e0cb2749c08f21263adc0da818b23c5370e01791e0833b0064011819d1af109667bc82591ed907660ec88710a8e17da5ccc2b3066e3f22450c57b067120962bd81830f1918ee11c928d046e18740058686889713a48a74403a3e24764815439f891e112a0aec0491049050e297863b0286) (q (ReplayFast.packedGroup 6 0x23c23fdc15512fa209449b45a392ae33c48ea8cd91d6912ce35c895e833b0cac0bd85f312ae004c011801f003203a42e98935041205cc259858d0bde168c477892502aa205c6888757166606722d1c57b09ba17cc2e985f710e203bc1fa80130046007c00c80d5119e05fc93091531d323a3c35983a1038223dc486852f0d723a7448a8763228d12ce2bd84dd0bee21c40778013004605cc2f982090032024c2d1817f22a612cc0e089008b472484477892500e2168a315c6b90ea61e9a2f7c505196d168e0aa8dbc87531ae4881417b82f60cae0ee894883af0eac2cd417b91ea0cac0bd83a903220d442c8875b0c3a075c1dc82031ede49ec19843a99966168c0c883510b220fd41fc8dbb241a06ea0ebc32b102a0ea40bd8cb30b4633ec1fa83f9029e075c25080b321164a720ebc5f307ea004c011850d058205e491387d882f7255c2f988e1102a174c1d488f511b221cc431887102f6082c0098023126a05cc195896703ae136c84584b9a12e257a0ebc34f03ae1ae448441d7a4ba49cc0eb895911be15cc29a8df90e4a0b9483e894082f7004c40a8023126a05cc4ab86230c3a05ec28686c711ea259c4af86b91d6a18ac46f417b80262054011893502e617cc1d485d312ae188c30e817b0d8e12e446c887310ea204c40787fb09b63ac479086b90bde23b23fdc8e9103626e225cc4b9122a243435c8f2082f724d42f985d302f623d446c887310ea204c40787fb103625623fdc8ed11d61fec3ea88e2903715cc0e0817f03a6055487781a50166033c0358138902f24bc4ab86230c3a1b1c7d5892889af19a485943a991c223bc1d4891f073a206a1d4c39111dd0cae40a85f312ae004c011801f0032174c19583a90972245404083b50ea6135c3bc918f0af2236a26bc5f30ba633cc7bb43a9865617cc2e9881512ae135c1d488dd130205ec40b43a98382260c4e68fc921c20ea43e689a0902f17cc2e983f511ba2f544c088c10d72489c4bb881712f923760e083b51aa6423c1b990e10af221c44728cfb232123063e6898089af0cac0e0881512ce41044a2432b8be6174c40a88e112ae004c011801f003223bc49789190ea60cac48f881b09ae1f5449444d78d72174446088791c0617d446e8cfb12410cae3a985f30ba60eac4ba8cfb124210842bc84d724460cac438892d10ae40d40bd859b125120564708815122d25d647788dd126a060c19e9179124924d61fa80130046160c2ed904b1dee249e2ed8cb4902b1efc2f985d30f86255c8ea83c7129a23d44a2895f1fda136c40a48e192ae249c6788e07128a0fe42928d1b11c223d431186270c3a18544ba893512c125d64d08d2311da17bc45ac8b5127524d63a98779129a348c46f8e0310e240d43d38cd11211236e480857b19f6236a493c1fd07f2149468d88e111fe0e744cf48e187f2149468d88d78722235a46cce0311c9235e1c9891091ab23ac47288e111da21c481a8d428bdf054c2f78974919f05fc06a84dd168e490a0ecc5c90382137406a8b47202a0762465c01f0032232607590a09187188c313861d0c2a2582446c6a9093d217e0a78155199226ea404c3c31a811ff626a8e9a8d6333444e346519f1e0a0c7a045139f120a0c79d443d83f2063484943b3a3ba448c89843af89b6459443a90c110e6214c2e185790842117c1fe843d223d0b3e28981ff0d6107767ba894d0f861ff41d781dd059e1f3447542cf92ae45140ee82cf0766217c26e857b057221c481a90bd0ca21ff41d7881b0f9a12be07980130032260445b83bf033216349608093095e20243ea851890371f3449647fd871623d2315c15512b10ebe7ba83ae8a6315cc29844af91d601c44d543b3870e2452167c2cf076612bc8bf45ef87ea053c0aa8d0d137912e626b84db1202425c48644af8f860ece1678f7513423dd447f838b0f6e267a167cf75059e0ebe1c388fe859f0ecc42f83af059e1e940ee914512ae004c31180230c3a1f5436384af119e232c46488d7033222dc2f884db0d723aa42c689ff02e614640aa8ed4895f245c4a285f1033248744af8ea9019e136c35c900912b10ece1d782cf10be233447a914512ae1dfc2bd87530762174c8e183b3030617940e191b91346437c4388873206a12e425788670a3a240c0fe81b91a4d0ece448890c875f0b3c8a2895d076607142bd9069219203bc40d88711186255c7f38feb0572268c85642cf91be077631585ef03ba06e416741dda28a174c0ee862b12ae24d43fe81dd126a0ebc8a2862b0ba6255c44688d5119242ec46c488da23a206c46190bd111a270a3fec927119624bc26e87fc926b1f0c2f7492b96d6480a485cf5d258e234e1728f5c875f0ebc1d8892e8bdf3dd44ab914503ba18ac46985ef123e0634969899909ba174c3fecc3d217917be4cc84dd075e165a0eec62b0b2245147ba8957003e00640ee88d312ee32cc45b891f01d2083493441dd8faa0772167c01f003207ec0c680eb03e907763158591228a255c29283f7059e26fc46a897f09be17bc45b890b1386249c1d081dc859f0d64315859106b6255c0098023003e0064167890b17aa24d446784df054224ac48c87c303f6063489081f5130601ac06786b924e61ff2495c59707661f0c4c1490b86b2188c313861d0c2a06443ad8d5d06610b3e1f283a112ae004c011801f0032) (ReplayFast.packedGroup 6 0x554875419d8bba30420c4c7db237903de26f84b481a3000c784406d80da034488b895c81a303443e588d681a301b44ae40818b12419a036c08100da0cac678896680db0cac03680d10102254c4ab84d10b8a117c0c480f70ea6368c3a9818909a217142f286b903ba15ec0c185f7231e21c42cc8867084206720eec1dd0af213442e285f710e2215c68580cf25ae237a0eec8df12be32e44a840f789a203dc4a2418989a203dc1d081dd128a0eac0c441dd89a217148de8ccd11be033c2bd85f710e2215c9398d0b0d72067625c8950831307f44a640f78be20fd400980231c0e22dc81890a11966047c2c1858d128205c446f88f512b225440a98ed081d713442e285450a9a17dc8918fe481d3033c939408180da254c06980810f6e1f0c4b18393129902064af8957122e020426885c50bf621c44a684f912cd02064b386270c2a188c30e895701021f344b040d38faa034a06ac26304ba373a069c94d0f92235a068c06d12ae233406980d101aa1efc4b340d589ba245c2cb83ad0faa2532068c957119a13742f983f507ee145c07b80d10f2203a406a89231252247c48187b705460ebc8b2892f124221dc35c858d08a222648b040e981a203dc2f985170032007c0748957119a1374311861d03121edc3638ea50d7224bc07589b4831317cc49489b101d708343fe40d181ee17cc28b8019003e03a44ab88cd09ba077431186150d4e03ac0bd87570f1203447518189125226c42e29118831313740c4859703be0e8489b418992461a4c496417b8be61f6207bc5f30a2e006400f80e912ae2334311861d0f9a1f0c36380f701aa248c494892f010224b207bc4dd19b23a92075c6150c461a9c4c3898d123a262406a86931d45034e03680eb01a61f3446140d3929a01b407b832b12ae233426e85f307ea004c311801f0c3a05ec91392a7018a034c0c485170d8e06742fd8871061e26c44bd83ab1e5d0c3e26e88f5016e3364742419d8026007c06284dd136a271c48a80b719a23a120c4c7c902f701b407588c281ef0cac0758957119a13742f983f507ee1f0c3ab87bf0f6e342482c8517138a267c4d988eb0d660a8c2bd83b309621bb44d586670b1a1142075c32b0f2203ac2f980f702f633c43ec417b803e00643fd40f782f617cc07585170b8e255c46684dd0026188c00f861d03121f0c36380c5033a26c447389b521be1ae443892731d0a0fb407b8fbe833b257c2e38081232a02dc48a4189831203ac4ab8993133a020467889a0831305ec2f983d5041d05ee3c880eb0be6342469187d881d71f544a6879112ae077446687d502f6171c26e87bf0bf621c44659035031203ac46a819d1306112c49d41d98b1a115a0cec4dd0b8e17ec43890351a862512075c7bf039617c42c8818d1af21d340754189936a350c4bd40eb831a007c00c80eb03ee0e8486c896682f726141ca88fc81a717c47038cb3041d02062e2929e80db05ec466895702f617cc036808101a606240ce820d061e24540ec87d50d610c3e0bd80d30be602040ce820d0faa255c25981de833b020448b41898f8608320c2c7530751034e040895701a605f406884dd0be6245c2e990ed11e9034e4ab808101a200640bd801f01d218746808cb3047e3a442c88d79122e251426e87671d2e0c442cb40d181aa245a040c32b02f6255c00f8019031a02040758d0e81030fe42928d1b12c634244b38d091a4613742f985d30bf621c481a85f10b2206346bc874d116e0fd43bc87a90f4e0e8435c87db102a033c2f780d1010240b447f8997124e05b41cd896c8103004c011801f00320202068c4dd0026008c00f801901a20206040839512ed03462b9851d0ef217cc2e985fb10e240d43d386bd0d761ea442b88750b2217941f8902d11fe231c4c8839b0842325c4b6886708c60d5c18d818503120344696843f029e3fea068c3ff08021f9c806860d0a3d01b646f806d02f60064195819d003e23242bd895709ba17cc2e985f710ea203c4388013004624d40b9817b0032024c1fc85250656067468d85e501a21b4c28c80d30306256428e846112021084038908710ce0c3c6fb4461830621d4407887310c621c481a81550a6a3c140d389ab13221e4c3e1862b1359034e0098023003e00644bc808112fa01c40aa8dbe81a3004c01181730032024c2f9801f01a22f544bc808112fa01c40aa8dbd0faa083a068c57b09ba17cc2e985f710ea203c43885e50026008c00f80190306034447b8901121a147421087bf10ce1d4c48a40d1830615ec0688155134e26e4843833d0faa265a068c1831e0a069c4d487d5132101b60ce857b12ae13742f9858d0bde22dc2e985f710ea203c0368bd503061e3449c406d8af6255c26e85f3065606742f7858d116e168c2e985f710ea203c439886310e240d4311861d02f6083c3e186c707760f540098023126a05cc21783f90a4a346c0ea847103ba0fd440b8f2f0d7249cc06780d301a243f40be84611222217c4dd84af1da6069429a88a10c5601b42cf852088c31ae42bd83f10026008c00f80190ef21744315921b0ea21d3c04088c512fa0edc23085350e521f8a40bc9bd122a260c0aa88b4902b2f544e3902d13391fee1dd80eb2379168e0ce858d116e17bc195857b12ae13742f980130046007c00c85d3126a17dc0b98875101e168c3fd8081104a))) (q (q (ReplayFast.packedGroup 6 0x15c000828b19c220843f98cbd00fa08cc07e80fb1aca34746aa83e10dfa0aba119c24305ce08d403b407d8486148c29480f305ce01dc689819f239100de03e8036846303d40808d051a3a04746aa407d904620f441087f30486148c02482331aca08c46b4844d0c8e32f4217802d00aa01f418c8235833e0da468942338092148c1cf848f1ad2105c32d842f0cdd08c629183451ada196c370866a800b001429182308003148c00082318c8618f46b18d6d068a00de1458ce080030004413881f0ac20cd42b18231066208cc002d2af004e00b401b8cbd1a260e9468e40018ac20cd42b18231066208cc6af83110486148c00287dd103a000487182351ad21814957803b005a358c2268cbc8003090c291800100aa4abc9588cbd0c8635a42268d6284670b4c16b92571ab100166af83110ac20cd42b182310662090c2db85b50a4e14a4170837705a235641ae8233056e001430343a58a4614a40d6817286d70a3413c8d6c86d3148c29491c886c7155472c42e7848a00b417381a11b264aba19dc33b051e09fc728433b9cde09f47c6411d87c204740f4820d0fa60aba151c60f0c221b22073d2c51215034e75f82e305c20b9476140c586d60da2049c7d90ed21e8a00fc14b02e500666b58e688027034c00987c10125004e049895f00da004c1fc862307ee007c30e861500321b242a685450986039c46684f712a60a8c4a682010f96258c35380c511e90a8e049854500da0fdc1fc86230c3a1b242618019003e153407386270c2a23d41ca89610bfe30441b1409392be01b41fc862307ee18744ae80930546253419d86c90a9a259c26180cf01c213f448b89510a96484a19dc7b706750d8e1be89488677258c151894d01261854311895f12ba01b41fc83f70676245c0709057099613144a886b3099a13ec35e922112a61a9c43b889907b10cee151894d0126257c4ae806d07f20fdc19d895109da0d8c4a984fb0d8a131447a8949019e0e941d743638c2a188c4af895d12c6024c151894d06762544276922110ee226443880ef00da0fe41fb847106fe1a4c353894906c60f1c26586b307b31ba437583f700da0fe426586930f660f6431743c780da033c260920f078e25121b1c06d07ea0fe41fb84c509863c7c7ec86b3022e1ba421c8e08867701b41fc83628547024c4ae806d07f20a8c48b833b06c713f46b38cbb019e237c2bd817f21de23d219dc2a3122e024c30e862312be257403683f907ee254427685790f861b242a689670986033c090811f09f6254c2e2916922ba25144a483b911ea0fbc2f2834d02fe237a151c09300da0fe4311862700460fdc00f861d0c2a006407081fd243a06e426584c50a9a46f411f82d109f61ef4138896324521af41b1409392be01b41fc862307ee1874151833b0126254c28d84c30ba61b22049c2a30d621874311895f06761a1c06786bb0d92259c4ae88cd12a212cc43e880111ea21d440790c110e6218c438903509e6004c01180190d8e1c0c46f8093126a01c44ac817302aa14d46e086dd20ed1c0e03685ed1966348c4a290bd12911b1e085854900d60c6c46f4109853a042235dc7c305451ac6151801f0032039c343c7c30a99174e3de89630d261aea19dc95f119a1ac44ae88cd12be13cc03683f507ee163419d80cf11ea174c34391f710fa02dc4008953021613d48d3433b92ba2334151895f00da15347ff89530a8621dc44c87bd12c601b41fc83f709963ffc35989f312a50a8e4ae894d12be01b42f686c712b23fac438887d01de210447a82a3196625144998fed0676245c1d58d0912cd0a8e15186c712b223d4009802311be05cc1078155055e3aaa363c6c7129903160628dfe8d8f0fd491388d68d8b01b41fc83f7098a038448b861d0c2a188c4ae84c30d92033c1fa8963111a23d42d585db12b215cc1cd90ef1282061c38d89448d7b01b41fc83f70d8a13ec4af869312a51aee35988cd12ba13cc2e3868710ee226437586b1854224ca343c5fb12b90a8e4a6895f05462332317c3f51fae0fe403683f7098a359c4a884391c0204c478c460d887210122fbc0390c5d17be1e4927c80ff00bc03f45e58b9243b2235c5df08d507762b981dc8117141c045415f8c7e057a2d1c57725c114c62e285308b330b7c42745358aee14d22cbc63f1019025e02080968a9b3374036454599d201b22a0c0af227910462ed84108a7710c430c88348a431e248ab446b934a11aa28fc4df223513e62e28854897317b484144b5839e3622259c579242912c62bd90aa895f0eb43af446389d248aa209c03d22910c660d0807c84c7012c17c902a84b301241a2849b2396453212ac5db082509367e583191f9d0926124824d1ff2098c1308dde849b09246ed8f6d04ca3de2124c24904aa092c1268dfa84ab09246f682531f5909261248251049e37ca120c2550482477c12482511e950956231825904aa09747b844639e5a3cac1318f3084830904123902888c317c42df856303e1112e308874a887f13445114401843a003400f80ab0d0d0fc669c83f087ff14fc2f0408d8b1e02340db43f183e6072413543d583321d721b1cf191e1a3c041b18ef087673c6478d86d71e2d0ebe2e48702875342042b7905886570eec07091bc86370d642c881fb2241042605a8108861f412c17e853a83bf0bcc17a854083bb) (ReplayFast.packedGroup 6 0x22f445888330f2e3a7c8da44d78afa01d426b4687981a308a164c5f1059a0b2492b872125b519ee02392948cdf037c23286628cd706e40fa46479d760bb47a845138a2609e432346638016005406542e984f20a0c1748ec48a031e1c1bc43f987f2140232ece6904fa3e1a32bc1d102bd191e28982771e91130e261827905063bd2261cedb04ee3b621fbc3f707f2130c03646438c86191c13b82891e7d191e7a6827f1e69190e141828d1af519063208e65051239da320c28f050e3eba31ec7871ac118de8c282688c5f18bc7c182831e6d18be13c82771e8514061fb850100d9007600e8d968c4f468414382771cc1185630a8ce704fa355a30ac277050e338a19dc33b04ee0a241438e5c8c0f006c00780ca8c0b148c69445018a0213122ffc011004205e22f2c017001605e22e9d2d5259201b4865422384460a5c7a145258b0a149223ec4e307fa11f22a5c0031e01104e01e84131ea915161358d39015a07ba29ac1b906fd14962ee83611df6151a260cefb209512de007814d105d12d600d800f018512ce308861321ba09c2256c65322b511e684f84ca88eb0a4408380fb1c250bee17d91f088b349ec7fb444d889a3b5c776444d889a3c441218ee2889b091c1288ede87cf1b0422042f78daa38ca16dc16d036908b616d822d07ce0bdc20a422d845a0b6e16d82d5089a0b841728edd1a563c3a16dcf0b0ec20b6c16e8eaf1a563c52226cf0b05c63ab220bc37123560dda20ac4151dbe0ba4757441585c20b8c75343e787ce0bac1728ede87cf3c541708ee887ab0f544f784e713d10f5627984e9173908b611689eb100e003c1b4422d809640cc309822c865b46dc0cc81f507aa0cb421843d996ca2d9c1d88b76878f080c04481b484c3176c2c1904a84af095c12d82611e95095e7d682571eb10dfe0fd818d256e42fa0e2cb2116ca2d9c1c5837f150607143e1904115210dfe1e38a8306fe2a121e3c38b072a2e1a1d7cb791b4a2ea21d2c1bb073f06d40c6820c870b14bc3cb401f82ea007c18041cf84de457c13681cf0b7d0dae13684b504dd0da617a919c82033c1c6e381011c610c9e30792b486331cd439142e78226471216bc5db0d410ade2c185708563177c25042af8b1a114a11ac74920a508ce39890d2842308cc108838b0f122ed4108839b046708cc5498385042108ce3c48a9684231e0455382110f021e24118c38317cd08861018191096d08463c08bc4836f42440db41db8a5211e20d8c67b066105de0ed90d8823b0b94171886c80fb0d240dd407783d2047c106405d8ee20c1a02bcd171b4e14bc6cd40438cc649b201dc67d0c961e74354402d8a46157c2aa86bf082a010c22c402b82aa296a000c02b1aaa00ec0008d371b1e00b201dc02b1aaa0a1c670402d851235b2015c02d197a000469b85630aaa00ac6958d13061a47c467082fb03a2356c0dd81a1007628a2015cd730056000469b804b0ac2155413182690c921dd2015c0011a6e16dc2da85231a26015c6ad90251ac614bc0158d6913e241cc67082ef1ab20de40e8815f07122b52015cd13000234dc02b8d5b204a358c297802d197a00ac2af85630aaa199c21c845700ba067c0db83e700ee33840238d8f205635b416982ef0286356203bc5230b6616940598077191e128425381350e120ac203bc0bb15e501762af8555005a199c22b8cbd1ac610e42d985230b4a274468e8129026a33846b284a108ea323a02bc02d1a26158c2aa8335037600b465e81a1000234dc29190251ac614bc520803b849e099c6a6865d1ad100b60008d370ac215540168cdf172200de3298774805b000469b80410b6e16d429185a524aa35cc0168d1319be34f4812864f05de358c6b687a31ab20de4297879502be0e1c62d402d8082148c29482f9036205da000c36b00761c1c00082a90075000601d80011ab60f9c68e4001807600046a6802d1ae2198c10d83350a4e14942b0855506d619f431686450c961dd2019c6f50cfa1b2a016c0011a9a16cc2af86b3006e0754019805710b210c46b4865704ba01f46b284c30db603b408c802c80af00cc02b8d690e1a0aa202bc55f0b661acc2658d050066347402b9017055e359436984ad00ed015e32c825d025e04d401686db1ac900de01b8057197a096c5bb8057197a096c35980011a9a16d42b087b507c601746b492a522162c8202ec057197a096c32c802d0da61b6c1578d65026a347202bc0370d660b840008d4d066a08842da856100ba49ec93c865f1ad209745bb87b522160c9c1088b22806f1acc01980371abe0f5c08e80571ad209745b4411d8b66157c26584c300fb048480b40378d6616cc2af803705c200046a683350442015c6b4825d0cb201f435c811d00ba49e45b1832704230bfc68e812f1a89047612e802d8c6e0b8465e802d2562208c41e866a80fb35a412e8b6c80ef09745d0870706d5015e0008d4d0cbe1c3493d8cbd04b649bc5b9403780ae132a019c3ed1a3900162aa877480030b8400082430a46001441087f3006e190c31e86410c6e358c6b68d731ad20d142268ce1197a00cc02a823100f601dc21781a113ce344a01bc001006e00ec02bc11d1a3900de1458ce100ae00dc0918d1c806f00dc01dc2831aa900de1218005006e358c01d8d05042235c441b800080af090c00280371ac600ec68282111ae2)) (q (ReplayFast.packedGroup 6 0xf2a48ac81717f112be2578b591891242e5ab83b5188d21662918858895f12bc4854911876a2f52486d0fb2379142e285929092172d345a446598cb2492a1d3c391074d242634b8e8292070e4454e490187222a92082c0ff020a36a247fc1031c2123f61c88aa6875b0eb453748f7872229f247ac391153523c64788e1502063a92478c0fd01ea3a12477c68311ce352c35485df11d123b621f8a2491d71a0c32786368c1b07941054515805e18320ecc1d90a29133e6498c991946133c65448a5991a22922a7c1930a9d23a6341865f0bd1221e1dc826c8cbf1e1c0e740678c924a9432f927500ce221a473c60f0c22498c11d48499092370a472c00b2459238e052917491c327ec1c889d2901b2034552405f80b6017a46fc5ab204519868af86cd0cca43ec33048dd845240ac30891848e2f16a438b48db8b52443246cc5ab2269235e0c681f691ab2e3c1c88a8c91a7083c0f948cf97e60e4455148cd841a2592443c065110d198633084c4859742a416548cb825225921f0c3e112c9232611c82370c1e002c13448c7846e08e400a8ba6856f148c15b46f58dea300a305c5f10c15231687281f6913f0dbc39082d0865f227c19741c5838a2a3a03dc02900f5228e04a80990b22469241ac4e91831107669c88351146072c20e478b843a1e2c7e648c38d1218da45fc059117d06ce0d9820e887f10fc50e48c18c9e337a45fc11b012922f63269110917731bc63d83fd18d522de91c8aec916b22d45658add07562af245acacd15da0ec455f43a395322a5c1d18a94915f2a641d3ca97074e2aa2454d28f155122966488c9509c6327242ac8551839228645285be90b7216c65686971949223605a80bb143d219e70b8e2f0a5e38e2432c6130c421aa2345c68b0f1d217e7fe87a31f9a190a42dc6950d32328a42cd1cd0ff5215635c8c0a909f34f4815804b036920de1df92dc906707f4703482f89f611948fa86a0904b2094534869914c9209634a869714cd208e1c880b5017628320c7c0bf110a062c0c7831e90434a5c0fa481f876a3f4240ec39117dd03de07b86b922a6147c2a8885b117e174240dc4bb0379205e5fa86b917dd10262328408902b0e445fb40fb81f61102406c39117e91c0e1a683bf25aa17c4381480787222eda3fec39117f115361c88a4a87f3177c3518eeb248a41ec89987a2828701b407083f90a9900e601c81428c6b14343518712872b1ae41ca44c987ee1322306c6350c19173e19a88d2878f0d4c1e3403b8de600ea2d1c5cf0b451cc61958ae482d716140b5463b8c364ae21fac3f51d2512ee2b484ba83db17b40f6421b843618ea280c5ed250112fe6db89af01f6256a03ec19100f909560b7825488df12fc2b841b7831a07e481e81b688330d5c2c8874302da3d4c67681b5144210620b5c16b04a9106620c8774881f1d64830878b21e10df6207853e813706743a181cb0a4617c43c3809b0bba1ff2178c75b06961dd20b3c18d03f240f42f881cb0f0e1ed439885bf06fa11ba04dc7870396315c2f885dd0396148c3c385bf20d6489c026873b0b060c647fe8167229a08bc8e690610c5a026c33980250eea02bc17885008fff013c22a424d849a3dea3fed227062e3ff229cc5390cf11fee11786a88efb1df418047f7874240ba3f9c0bb13f91f9e2db81f68fc7004c01247db890a03223dac0e125ad06ee3ad8191037506fe3a981be8f2f1dec1974793831e020c0de43198f0e1d5416283188f1b177c828457589e241da221c4eb0aea01cc33483fd23e61ffc221477d90ca0bfa3bdc5710fee45623b3c66908851d862eb84f721a904be097811923791d7e7fa82cc8ebb121424985be885b005c0c5842c821b053c0e8810d01ad1d462db81ee8e9f16ac0f7474b8266128a39ac1c517511cae0ac872a89af038445743cb89b2135a199c3cb0eae0664199902080d3037403447238792062238dc191077240ba050c0a1027d1c2600990ca878f05a41e3470399660dfa37ed15521351bd634c869719550cae1958aa083470d040d14463816e118a365cd8b0a2d0dd62dc85bb06e918e605d86388d8b0efc1a383ee837716441a88775037649dc198438f8b92460a1bec6250049084e047867882a3054410981510f9a0e2c60a421386fa2fc20a8caa117c205441c88bf0806f192401b41a980d60e3a0a8c151035206441dc902f04250e3e334877a835306a46918b3b0f9a17240e091891bba1de460a415195422f840a88a4d06560ad460186c51a622efc1c78bf08d8b177c36282bd06961cf47fe86a504551b163db86c519020e3c61a46c597e24b7c59d439589b649ca195c7cd073a3052109c7cd23522efa0a8cc0302a2084c15a8aa0863f02fc85b42b5982a0e545f8421397a62a8452681a91c0621c481a85c90ea630543bc87a70d661f54609862b181249145fd84ed11522dba0d4c7c3182d069e0fe832a82a31f343628aa10d8e2f4c1c882d302a21edc64041518306380c43e884110ea203c4389035106215ec3a98bf1067a069c1d5902d18ce06a41908151063e0f743be824b056a084a363ca370722297a362caa1149a2f4c7018875101e22845df46c18d2e2e7a35ec6bd051a0a3c72246bd9d120a2c7b346bba00638fa2a0c54101891ac66698e3e8d4f05ac1e3432d9c0e0cb22bec7790ea6061c1da8e0d1176) (ReplayFast.packedGroup 6 0x1a204dc5f509da19a490340598f861f5402c4095987e0e6c612405980b20d6403040598372018418d8dd3007e164407180f30136348c0fd818d0be235048db81f50b5616dc0678059239e02540878179023601ac085822d113611345bd410b871e13cc43e880125b2042a087c06103f606340fa80cf19960c6c0358dd3007e053c079809b1a4617c42e48943021e0fbc19582910ae63fac436846310e621f43928863100242a4299810b043223048ba83fb099a13cc1bf84a31361054e36a8fbe828717c494687512039046e69583610096479a071c7cd01c6018469186f71405043e293875502f6228a071c06106b2026c0fd818d0b92038c08d894302a60caa071c06105a607ec0c6866b00c20d642c881fb031a1e4c0a1903d1ba60c6c01f810f02ca22148c5821d01c5046e1ac831b1a4607ec0c6843d023607d40f783a1038e25144b9896b12de25a44b8877f0ba9046e0c681fb06b2050c81e810f127e2212087c31b021e046408d80e1028606340fd8359087a374c01f8d230be217cc2ff81792532069c0d185e102fa128c20d815b0c22391c8d141a78b22186c3aa842c8347043c08c803f2526068c34588830b7d068e69e91a282fb463480d80e282f7164439b8755088d054e2b981fb031a0d644a190431ba60c6c01f8d230be610f44a287cd043e185c30f8219043a1894314841b0efa42a4364886310e6459426680e303de16ac2dd84c7099e43cc24f40e38232043c8d140a9802602a204dc70300c30e44030809b01c6380c0a9857b02f9054e2f9817b00c2083c703809b07224492071c0610a99026e0d380618f861f340718061065a380c43a880f0136054c0d18b748137026c5e240e380c205ec50140618736018404d8bc680c30ce43bd839b0faa0184196809b0b922f0c27980e3077617c40cc834f034b1d6c1124061865a026c19585c9178613cc03080e39766453c5b1406189e624fc49e80131c0621cc43185a303ba05541dd835b10ee226443e880110ea203c8608853102621c481a81d50b920e44184819921420d3c960875b019e0b1c198839500c22ef40718025004e1e5421884f307e61c9c394857b034a1adc35a88051bb2222403885750a9219a43ef41a58ef217443d586e90aa20edc0d2884910751dee1cd817b013627d219cc33907062f9c1cd833981362f1404d838b17690cce1cd8a0885af148c16b432d8f9a2292112c77b066105ee199832d044a05ec1c888910af6380c43a880f06721edc1cd8c4686672204199817a912308942a6488182f60cb411283910f6e0e0c1cd8c54903b04c4228432d8136201c112c7c302f505f643a880f044905ee0be817b0136201c3e4839107362fda0d3c09b100d05f63ea817b82f6069c7018875101e15ec0be809b07222edc112c339179505ee0be880d02fa069c0bd8e0310e2215c1c8832d2142381c067811f01c21b3416f881d09b646bc1ca82251b4231cc22e8d1a865b026c0be83912475069e1c88a4b02fb1f340fe809b114a15ec701887110ea203c19681cb077620cc0d3906d03e605f4067888106722f0c0678bc7072a2ef2440ce0310e22f54448888117b20e545bf489198520e54613432d914a026c196809b11ca380c43a880f0af60ce45da8891071630ea472c09b17660e0c5e448a5813629141cd8a508eb341d420b432d83fa0efc1a7832c84ab0e441ce88a4813709541c88b691212380c43a880f11ca1d6404d8255072224340c1833f210a2fc2486c39104aa23943ac8d311795242612a854c91cb0e4412a88bd870e2f6a452c38718a91d6612a86fd87220e745fb46f7871627e212ac7d50f8609521d4c3a9121a3e6216fc6d3122900e616f8038899f2294267466f8cde2392362c32b122d149683f85248c77126c45e41679822059a207c561081d12de00d84b688870a84221442d8a5210b22e9c7590c7508b6169822c84ab1f3412a4431816e1bf2188c35507dd0b9e1ce838718c1095612a82e706220e7460f85c914a2280c37b8b7486230e745eb42e7a2e60e741c38be684ab10c40fe835504aa0b9c0d383bb0d9a086c1888a4f14c60e7419f8bac86230e743438a631e360c4477942e7870e0d541ce8a5b17160cfc531425586aa050c0fe8bd50ba62f2483691b3034e41bc1dd81cb0aba065c8fd91bd21960fbc067812104aa0b9c35686c50176139c48446c5873a312a12ad1fb17aa0d5418f825506561b1470181dd10e61c9443187750b460fec2519271209d1b1652c905514a9174e1c48bd6886307f43628e07068e0efc2e9921d259206641f8800b05ce1d6c198843120f24b924acc5730af628da4abc80d17f22fc482a8bee8c07119427d860301be0c7a015c02b15b520860c68821217d254e6228391158d254603a8dec82bb12640ae494d8da21c4a4a4d0bb1681251681e8143212125060c6894292773b247db852f1f8d24e62b98c688ef7148c2c1877a926f45948f489e285e31d0c2c182f0926b1cdc882436386c61dd2499c7b30e2524be27784e918c90df62c0837c925b038426b856d03e924a607a8d068ebf42843af4925816e1a4c23e492387222fb2490c39113f5241e6448391163512be48384ae923f19a451448b7916e2ba234cc6950d322d6a48ec7590d9124661c88a92922f2d541c88a768bcf179c8464851863e128a1e5c66910a2))))) (q (q (q (ReplayFast.packedGroup 6 0x40d402c811b249d050e072810d00b20cac011871b02862cd42b985c90bf221cc4298871206a01645978b43167e1de43a984f30c561e9c59c86b3028a108c92284cb166e033c23182a11641050e01184ef0b92016419585730bf221cc38d887d100221d4860885310e240d442b8b2f16862cfc0c28b390286051602c85c908ba11948448b3682871de4590811b80e632fa086c39d17ce0e7401590bb0f86308a072c32b0ae6008c0728feb01d6043452285c9065615cc0118feb10e6218c06d80eb0f86294c8b48a46821b0cac2b9802301ca3fac0758a51065615cc0118feb01d645da084c55121dd03ae43a880f10e6204c43880ef038205540bf9007259e074a072c059073a2d02015c05900562cc2011c7cd004603ac1cd8a0280470394004832b0ae61f0c07581590e5621b408e82eb05ba46ec011810d0f9a0422086c20306b23c2c76f921f1d5d04265358d5314ad008e3e6832b01ca03ac08e91bb0e5600240118a5081d71f3400480e9873a2f12072c7cd0656002403080590e562cb204ac169012a06d206dc2bd07720d1c45c9047062a1df204ac041007e0c1a004c09500120cac1ce87c3173217242b98feb01b6354c27f40db86aa21cc43182bd077234d445c875b06e21df48178037033608ec30c8636812b01641ce87cd168101b60b982fe80131f54004406380b22cb2030c059168100ae1c58b4080131f0c01580610012018c0368c2f07361f34631406d865615cc6a987cd012a008c1998a0680c701840158059168a0e6c3e68b4e80470d642c882030f26246c95d875b1b76006c007802302960cbc2e9823a80c300ac03090bb084d018602c8383165900ae1958009005627e43e6820320860f1c5f4857300c23fac6a9887110ea43045f2903504062f2448d82211fee018c5ee8be716ce004c035909101b611b427686690ef20f9a031c20304423fdc5ee8b6703522f7a030c059166100ae3e6894f00b20e2c4a440098f9a0cac0158009006b0e745f34009895615cc02c81c307163fac438887310ea03bc4098863101e01845b08a6b1392272c857817f02aa168c0e9900706ba00d40c0809d028a0022030c059129100ae0308387065601647f58877113221cc409839d169e31840158c630d72136c91f9181051e1baa030c387073a3162028c051034501660288059072205ec3db8bf880a301b4028817b00c601842a184e9016e06c4439406380c601b40bd8059072244245f6405180da0184031816300b20e440bd85dd00a20674072816520d503964a581cb045901b602c839117e2046c0b1806101d201641c88bf5046601b405b84e91fd621dc44c887d100221cc431885310e240d42b98063084605ec2e480eb176e05648cb917b01ca1c942ce859f179611fc3a986910f4e3ff436a86d90b4e118c82491f281d7058c030805907222fd4119806d016e13a47f5887d100221cc4298871206a15cc0bd818d1a622f2c3a9810921fa0e843d487ad0b3e16548bd86d9021901b60368059124503a602c839117e205ec3e4806d046603cc0b180590b920e445f78bed102e2fd407581dc80db08cc031816308e205440bd806d1ffe177c6088573039601641c8894b08162fd4279814280db01641c88bef08e20544119817b01e6058c3d285c900da2f2c3a981dd061101b602c839121421f24067895680c7058c074806300da069c1c88059125e17242fd887300c201641c88bed02f602dc0d8c73b0635069e29184651a3605ea036c11b00da03a402c839117d601641c88bf117ea2fb42218b6882cf187431186c907ed01b60b1806302f6072c235839100b203a4031816300c205ec2ef8c110f0e072c350855f0a5201b42e48939031a050c25c90a121fa1acc1d091990ea62f2a0a1c5c90bf221f4400810980b2033c1c8810917e901b623285df0be613342778ecf098a263c77586a323b6012486a40638236058c074805901e60e440a1817b0f0e17242fd887110ae072c3d285f10be614640b3860508ba018c4ca898f13360b7c68f406382c6072c0bd87870be218142ee85c90bf621cc03687a500c2063402c83910d9a205c790922720d60fec0a7804d02ca06b488a8e0b17da11a42088489004a103c4788063056d059e2f980e901e6146402c83910286058c3d28061031a17c436688171b4216440b383510eb60f140d8416780b20e4449c816300c206342e48167019e2f2c87e875307420b1a0b3c3910f4a255a08dc7c902f503a60bd87c902c601640308391034e058c3d2806100b217241c88c6d023626544c788d11336488c96b82df01d221c208dc23302f617740b180610a46489c8358225009a05940b3811a844b08cc030816b02f601b40b181cb20d60594112811a84671e94119431b8b0a14f42a3814f07f611ea119c05900c20e440b181a7046503962c8818d21420d443ad83c506620394436872524ea1dd2184c7c917e908ce02c839113f605ec0b1806100b24b5c0678232858f31b440b919884670e443e48956845b27ec112c18d03f208ca0eec5730be6415435c84db019e46641d08188834f1ed44fd41a380b21ff20bec16d0e8633b4812830682f7016437e41638722016445e4143941e282a071c08f087a429c2c7818d03f240f40b481630692038a08dc0591241038e0a180e2821f1dc415d410b843e42c2071c0251022) (q (ReplayFast.packedGroup 6 0x252a1d5c21d0432468a1c0c93f0756087410f83b506e20e641c0898a876b0eac312821d0432185c1f186430faa1aa21d5c3b5127e0f8c10e82190c86086410f83df07550ed61da821d043e0dc44a343b5870224fa1d5c79d01cd0e6e2d491be872b201c549438fa3ca40ac023833a87170a2c79e430f83f6004c6918dd306b21f0c0a7838b08321f3419585730a6a244c085890f0e4a0c3a1c5c0131a460e3c1c4838107150e3e47d853487171f3455c43858c860fb44b2438388ce08bc24f437f8e8200dc18343218a224192125d0f91d2a0c1a0c1c3430ae6170c2fc887d108221c441883ab03060c841ee824b0e5d0d761dd875883eb06641df81f48683171c6ca42238522088c116433998de0e4457f433389b6139c6004331919e0cbe02c8a92865b0e5c1c0838d15990ca647b8b68863749fc2f586f106ca09ca140c059119d054e0a98fbb1f821b5c7e1415382a61b8436d8fc482a7054c7de422d99d61b7c3728fe084471b743738fde835306a4146828b1c6906a6710828f1dc9065613b8e190a5e395a0b7c28704fa3b142978f8682af38f4729825d1cb5034606882770a9503de3e68035021a0c6a03ec3e907d601b60368283051a3c22036cedb05123b9201ac7cd069e026c07b807d00da0a945538035028901b63ea834f00fa055c01ac75b07720af469a90471172411401a88e705020654134806c82af1d6c03e809b0be6055c1b091f11a7a08a483988b3006e160c03081a714762a3c58d8af906820a5c4a8415780fa026c0a28ab914762a3c1118b1a81ef026c07b87bd1eae055c55340f7877208b41a382bd208e22e407b91710e4a1d1c18a832b24ca0bfa07bc3b9045a0d1c15e909f208e22e437c917324d60dd4265917d1a6a026c2f9807d041245c41f78725062a0bfc0a7886d06561fe40b782ab154e404c38687110e0e1294228888d01ee38c203ec22d013601f40d4411d823a1902116c7cd04590c7613e8f84845b08b418dc09b154d0c4e71382831c4108b63e68157813605161cb8bc481b741e4322821281371e440a2806105421e4404d8703028a0cac030917302ad026e3e187910b8e05141958573045a3fac439886301b6018404d430f8ef217341c4869515b108b60a2879100c208b2184c39914fd02d605a87f285e338fc809864285d7207422b42d58d62190a163d025061d0afe9048cd324150ade1b084c085430e2454b42358bb64732119d2eb23dd05163ea8144846315ec2bc8a30828b0e740a2822d87322a4a112c4110a71088e1a08222828b0d3c0a285f1077e06640d241458f2200d408681448443063489f42178f3a0c020eeca2f06e62af20e9c5db042d05163e1809b81364a12015c02b028906562948195057e1e5a0b3c06b065603cc00492a70ae62aa40b3916510ea43040e98a8f15f22c6c581876683a70cac2b98779231e1d4c54a4167899a324c0b388432121071676582e105c60b5475e41c39576016461c416382c628120ddc4f5081106c616e8fa68353018c55341a79572018461b41a395560ed4538416382c627820cec30702960c020bfca7902fe2a5a0abcfeb10e6218c54981571455066e0cd856d085621fa0cdc85d099616ec4624187983a0ed459e4181837205ea0bfc5c722ba2aa20bdc735021a07120acc10d02b105de3c487eb06ed058e1da89f682ab055454a415992622f8a0aaca9707622aa20a8cc5d071632b20a2c14518be0e0c61b414587360e2c616414389d213cc580411b898a131c214866481cb03945454109960a2c743498b1e81f7184c16640f7994213a42708a1681df2c7c53d8a3b06e62b22075c3b5152903965488a2914da0dcc54040b797562c9c5c08a8b112e2ea204dc5c7154d01f61a9816d0b0a0af48be807d05fe08d466f40678e86444a01ac34707720af419490450a461d0c1788067060100ae0158387073a318a015c02b217600d2039c3ed1cd5018e3e680618656018c0ac857300c2008c2e485f901d61cac436872505a601cc528832b0ae61f0c2c8835901ca0ee43ad81bb03221dd419885e524e901ce19580630e5608c2030c32b00c61cac03040638faa01cc5e287c3016e01cc0318bc300e6008c19581c1013613cc2b985c90bf221f44008875218221c481a8bc717761de423281091772046c5b140b7804601cc03181c10f862ef45e180f7178d018e03180738f860cac2b98073016e01642e48b4101cb2f5c8b48c22816f039438d810c80e71f543e1814301ca04340a28072813713cc2b985c90bf221cc429809a80e730842e4832b0ae6008c2fc88730e36214c43880ef03820d4c279807317b2061c8779153019e303c7ff8c07013702dc349859502a101ce01181c1065615cc2e485f910e203bc0aa84f310e621d486088530a3a01642f18bd9030e43848778bff019e2494603846500e603ec3598163249d01ce279829116ee01cc334809b244a11020b1c2a1013503ee23280cf218231e42659127083e154c18e83131eda3df436e80fa82ab2f640c3869c828b039408681430656008c0e087790b9215cc2fc88730e3645a45ea81510a3a178c401845d10e203bc42b851f206a05dc5e88145179a2f3c084d2451ffe1acc06781090f4d05462b985c90bf221cc45880b70d2613e41c2917a828b008c27987790b920cac2b985f910fa200443a90c110e2) (ReplayFast.packedGroup 6 0x36ba0e0cdb104fa378a0dfc27f1f0906f60df81bd1f8106fe13b82891f450656195801980320a1c1448e7f1d1a14bc70f416f82de189a00cc93b051e00620b7c16f032a00620dec27f1f1506de1dc8347208e0c5445c419b81821c220c7c83303960d720c5c1fd077e06640fa903f106e048408988d90eb641e42d041818fae2a8c0bdc39d0fae306a009c0130335038e00980e282db004c301416b80261e2a0b3c013105d059600988c482af004c0db414580260c7a084c01320c1036e00990e4815f004c89d409b80262182047c0130fd5020e00990c480d3004c7f94025802618b2011c2a1154d00263e6800900460d4c04781450012008c1a9839d011d008e3e680130faa002410187c30046036c3eb8585015e1a9c3c98821004a1c540348a87151a2a3c5488a8b14da15e427687790136474c81c8a8080d3004c00487d50f86036c3eb80af0d4e080c2c28793004620841ce8068804b080c356802507dd01a60098ba9175a2ec459580f7021a17240e08b850fd606fc7ea881f0d72139c3bb8ba305ae2e7a011c7d7001229f40308013040600243ea80690a4616143c980af0d4e1fac01186ad046a176c0418d490ff5008e35380af040616143c98022815f0e040b68c408107004c2ed816b040616143c987d50fd6008c42c92531a6501a63ea800900d21ab42c58181001202ba034c00900d203dc3eb8b7080d31f5c0098009040605ec0c6854507c2086442788c9078e42940118559010601a2057c0f716e10186030839d1751023e1848a8e8047009405780090fae008c0478013040616140c785db1c7e0b1c4274023840603cc084802302fa213c35d864282131f5c0048b70804b009406dc7d70012023c057c00914f9023e0318b70804b004c06d82a50012080c3eb82db128242642c2816d12aa023c099812502f6444c2b6818b0fd61d240128cdf10860bfc1e9892b113e133c2ed80ae81b7004c101884f021204940da87d702ae161411081651ede036c01287eb014a0f848874157840604940da817903162062084c203109e06a206dc00902f603dc1d7400984061f54004859106b23fdc3c981bd0ab606d411b818b006e059c12380db0f9a004c145827907ee0c7c0ab8109209e1a0c6d7825b1ca5036e009824700120d6410185910f2606d47fb8237037a062c2ad803702ce1f543e683f7063e036c13e83e70d0643cc827841887ef185c8cf43e79b9a3ca41278f36848f00241ac82030b221e4c0da8ff7046e06f40c5855b006e059c075c7d501d5059e1228247008a059c1478f5b1e66093c6eb4245851a09146fe82431bc1091612d82451ef5091e00983e707ee093c7ad842d04fe091c79b43f780263ccc147827f01b6091c79443e78026375c147827f01b63734123c21d1b0100de01b92e882cf036c1468db504b639da06dcdad1c76093c720408b970637a2004c08b07d2080c3ea800901b623043e683f682af09741238e4c81b700243ea87cd01b504267228e7519ea33dc13c824302ae23bc72740eb8f9a1ab2004c7d7001102261ce8c9a8013022c0928009040606a2004c01301160f8c08c8089011e04cc3ea820301e608648128cdf1a7a2e44865826d0c1e194c524927b0b221f343e18037208622ac151856b0992133c004844110b60f9c08480eb02cd11067ed8f8104a23f4a004c00910b63c7a0bbc01302ed0fde83c927b08990f4e1fb828d051e390a1a0c013024a030440d426d824a1d2a045c359011509061208283051a3f02120cf6705123d2a11ccfaf04823f02109cfc1051e39b2045c08b0406213c1e382690c92084c124808f204a194c524864f0c220fbc1d087d50fae110411c84cd024e22fc19d826d04de0ef43e68591006e15ac3a6885d07a60a5c1a08bfd10aa19a47e143418656018c2b9916510e240d455487ad06821a1a1e9c32b1832018c2b98b1b06822c7211cc0130faa080c1f7808b109e0f1c13487d7047219241098249011e020c6a790250ca6292432782190f9a16443e19043227600dc1e990910ac215ac4218443099e17842a083c08887004c42844418f660a8a1fac27f1f0d0f0667e827f05123e22120c2511ee508e60458203109e0f1c134864904260924327861107de1f541e0888705460cec07b81270fae306414b81528427022c101884f078e09a4307927b1fee2322045c2030faa022c3218e3f014a09bc3088619014a08742c887930476090433c821321260fd40da8431111d022e3ea82030f9a41e4045824108b208e2045c0130d5a41e482780db0c8a19e42c88625037a141c75b808b03160284012443f873a306a0d1c1a3157510f67b582891ea110c62b6855d21a110b6146828f1c8110ae80f892a884f2d4c1c88a7487c30f8432140af802615a42b185bf097602bc495441b98da31ac63b84d91905079e00985710c16079c80244198b221dd2207cb1d162a29e407b8910881715842b3882c881335f48668d1483d746f423081eb1fdd076e0ed88a087f73d041458e5e87ef3d941458e8287cf1a641f343f397aa1a5c34a8c4a806b493c01a8b7087cf2d7c34b8b5c83bb2b740ee8a72878b0f9c1e283f309aa137465143f391da0f9e47c83e709b6137c50d43e791f228642798c9c878b32a421f84e9193d0ede7c582871cb500fe01f923c8007000c78f43b5876a0e4447943b58702))) (q (q (ReplayFast.packedGroup 6 0x1a15cd15f0b7d0a7e6618cc10b7d095e6c18d850b7d041623a810484ab0f241d44157865a055c1c3837b155d08c615e834905fd08b63ad84188447311402c8abe83af48bc09d41c98e421e3a0a0c1ad041d03fe60189ff09d2135465340f981fe03e46d840fd81fa05020e3ce13020e23fa0dcc2570372097c7a141c38bda12f20dfc491115906be0d7820a8373099412b4193832628442758c18832713a42738a12830b106c1c881c683071edc47e417b86c2129a0abcaad072230aa0a9c6310cb6094c336414188ea384c07a8e6a827f314c1c88ad68237046c7d882771f29046e14481be8163095416b40818c9e1fba02dc4a30942193c23386a880a3016c04081fd00a205f40a0813f09f6038423284d701be046c3f080b105b615b43a74141852e29f209fc05b02fa01444548081204a1f5c02d87cd043207f4028818101ee06e4384804b124e0cac020819b0d9a05f409f906d0862071c49b8aa6827f05541ed8e7b04fa3e5a028c08100a204f63e6817a8103016c09f8041010207fc154850a8103086409f800f0096016c0ab81530102013c023878d02fa04f41c88051083629846438c6b18ee1ae45c68297079504f602d8081027e05f40a9804f244e011c3c681c7028204f45738aed15c62b7c8b29055084221c40678857206a06142cd8abf214222ba0a0c1930cce016c040813f009e011c3c6922702a6012c0be81c70432003c0ab81d70386072439e814110e221f442b90351082088c0c1855d0ade06643ba833505de0f741d088b5039646b20c1c22d150e2bec5788af30686060c87b83dd15821fdc567422d8cd22a2454884210d72413487b859b019e43fc5414223923e28c20abc59102ad07261c68ab10cd229fa0e1c05b02fa064c0a98af50cd22a2a0c9c05b010204fc02780470f1a489c0a9804b02fa07240e3800f0432064c0e1920515cd070e02780470f1a016c0be81c30392071c2ef81d7027a2b7c45b91650842448c44941d7853e0ca20e1cae3053e2a220c9c0810bbe05f4913878d0dde1bb4348819311b61e8c392873d0ed6055c0e186b9156a28d48138b068387070c51e9027162507260e3889510ae40d40e48ae716322c2457a90f708424aac0eb8ad7019e42844a941c9913a21e444a885722ca2c4c5838af30d7217d42c98d1e8283071c10c80af028228dc8b28a388283071c0a081c716122bd454581930795071e0e38b0909b22bd20e3c4ed09b62bc20cbc6ef23d20ae20a9c05b010204fc0279227008e1e34020804b001e003400585df0432141c80c90a705ce110c18484550d22193c22e86670ce60abc0348229083e05f418c8935032e054c1bd8ff115a62b7426d86b90fd9065e1c88051027a314c5308c8712a614742bb85e683272c6435c8b08827f016c09f808181021f620a9c17d027a2b345738aed15c6170c681414184620ae209fd025043247e40a0919d0bbe04fa0a0c5df0e7a04fe3d190c30736236c08a812b017e036c0f7413d8e62014463d40d982a6088c371822c80b7036402d40dd8bbe4094134839b16a103662ef86a30a1a4094251839b061a1e8a02dc50d00b6409406c80dd2596363c46f40dd80b64094383919a81b3016c812850d0432065c0c987070885016e06c850d043203740fe854f027a04fc02d814081bb03740e381ff0a1215740e441418a1a03640a081ef204a47e446f41c981b214340ff82cf0b0e175c0f786f302b6408a058c0bf039202c202dc05b0289037628680d9028203720e3c1c7063f2a9c1c98a98838f0e740e34141808e010409d40dda3f209a4324871281b303641a381ab01ba177c0a081fd0b5616a40f483770bae0c7a0a0c0dd068e1274327850d19be1c1c0a043478a1a08641c08347204a128c089819b13e224ca1c0c111204a466a1a3d0250a1a03842518113013e27c430786111299071e1c880591909037606e800f23f2071c29480e10a1a08642f8902504d2128c1c1860f0c920444089871307021c2206ec0d901ba143410c87e3028a013c25187070a1a086406e814501b21f8c0278041094606ac35182db0b7605040ff81fd068d0e063d986d086bb0d8424f4347822207a425085b906ee0c7e14082d785ae2b341c48aea861f0e4c55343098be23bbc16dc2190fc6051416d42e78b7216a402382db809e128216bc39306f62b6a12dcf231e3a3c946e48eb30cb23c9a0bfd1cd0d5d05f6552880d02fe014459f880d072e2f0c0bf806304b60d4c0be40678b06019a12dc80d02fe0e7407b8bd504b60dcc3e68a6884b720341ce87cd196106ee587839118f905fe5528c19073a14aa0a8c5b70b6216f405191eb028708540da402b848e075400487d70f861f3401582d717860b6c07b8bd504b60e5c4ee8b1d081e2c6c39f85c723722c2c2be8fd50af21a440a181bb15ed00ae1ac81d5005605f412d8bd501ee054458a402b978600ac16d817f16350b6e1cb8b1485af0d6438d817d17aa096e195825b00c615cc2e1916916390a8629f819484b72c5465788971959091e123825b167e016460c425b848e240459f8bf50fa2348c173424792022ba453c8d23061e2b6458a87d107122c6a11bc00104ee09e469d423590be02943214221850e0a2474442039c4e0a2471a41f583ea06d41478f131d663d1c78c830b03a228b20fac28f1e1907060e0828704ee) (ReplayFast.packedGroup 6 0x2401991a3008a04341ef801f070a1bc411b80f1025d043606d810d00660c42086c7d5021904be07286ad0f3648d2086c0332346002402283eb003e1f341c2803323461ab4078c49b04c1036e06d80e881cb1e8424e86ac81b7002401991a305a600d4032c3eb045100fe3ea834f0f9a2194166403585a6039c41580d280670fb4072803512ca0fa41f683e301ca07ac3e187cd006a00cc01f80090302043407b80ef0712077201fc7cd03d60a94356907907ee0fb41f180e50f8600d41b8817d046604940968113017e030424d82430d9a00fc82d904f055e19fc2b28379102100fe216840e80670a942f8803f0d5a0fdc83c892d0302062c0cd803300b20d2409c815510f641b40e5812f14fa158c159824c807f24ac1d78125022646f490e821b03e900d63e181eb054a03941f183ed07d2087401a91b708020fc483680db031e06ac137901f237a15742b686110c320484089817d07a603c435e87690cf200fc18340358f9a07ac00482a501ca0fb41f480350d5a41e40d58683002a413c35490f3047610448ff80d3060e0ea201ac0e507da06a43e687c303d61f5c00482a501ca0f8c1f683e9024a04b40528cc719a645b4308861900ca19e43b4817d006a069411280c1003e034c1838373076603dc03181a2844b198c447823b01a60c1c61982451dc9069611280cb111e0df2032ccd3001200d41848cc5118e08ec03280f7034a40bc8fe841506e500d60be8035076509361c5824d04ba09e420e424d849a09f41e582671b59093620e82671b99090e232924d0cfa07c20fac3e707b107c626284c708521bec36441eb8faa0aaa0dbc0d301d104f618080e882733e5c73d827b1ec1022609c84f309e2022457a413988ba13b4513839d13b503c637086db083503963ea805a8103194c66f402f8872370c01787f480b70aac00487cd204a06dc1f183ed0522039409e81f50102293c51d8a290d2a171c6928a310a0e016c13684a313e21152040c3e3036e04f40fa80f701ca0fb41f48081152a0cfc53e408181ee23240fa87cd204a0aac1488aa7152a29f455286950b8e349454d85070626016c136824d05e63d1a02dc2ab0a0e40946c780811182193c02d9245086204e413485ab03e203c209ec7d7027a2a8a072c2ab0fae06dc1f183ed07d207ac3e187cd0d5a00240be80e5087e2a8a072c7cd01ee07d446480e501de1a5412141f58f9a018c086858310f60ada0f5c3e307da08641558709036e1f343568ecc836f0f8c1f6915f04b60aac81287cd07b623741dc81b7088e07d4113836f049e3fbc0f5855d07fd093e1f483ed062a096c3e782ab00121f341ed88dd036e17f4226845907c60ee412787c30069116622c824283eb0fa41f683e30556111c2fe83db11ba06dc12d87cf0606194c66f88c30ed207d2223c00907b6012c2238269212a184413791ff0b060ada223c04b05e61fa217bcc190d2e301212dd15f062a0f8c15590250bfa23ac1ed88dd04da128c25388db036e13ec2d585db212a0f44195822705ee0034134860f0c92404412d42f7a2be129c2ed832b0946141c136826f203e184430c867904b70fb41f48867051e090c12d417ba2be0eb40bd424f9e320a3c71641f583ea38b4226824f03ea0bdc5ea40db9fde100406d42f7861638a2127c1f505ee38d2121cf131de2111c127824317223b921eac3d518322e6c27589ec88c71f343f244619dfa09e4770445d942e0e744eb4459904a0cfc1f9444d889a3c4a223c4471e250bde17b8e36889b0a3c715424f9e263bc41278dc8888f3bc41288f2288833b841468f1e87cf0414122844107ce093c13f8f328887110c13f828d1e75110e7d082791ec911066e6827f1bad10b621682791dce1b6c770442d9e061b6c77e44218192030c24e80a3014e1e6c3fd441f8c9e4ba2207d2e71dfe38cc13c8d8f1dc50e2e1c5827d081d107679b828b1ca5106e745828b1ed1103e13c8e44818b457c06280cc87c339241418e7087bb09dc73643cb9ca609e4720426b8d2a1b02066d15f1ac2033413543c992322aba1e3c32b18610ee63eb82a887170e2c72d422981a208a4143828304ee3b648e38e2484533bd413e82791c4e471c76d40fba05608a400780fa875f0ebc13f82791ebd0ebe79c828d1f2906d601e804503690eb60d5800d23190e562b98394875311345b1438f871e468a1caca71157645a45554373956e0e7461b432f867a20fa074c395065e2f0454987d101d10cbe1b9832f16590dce1d487c3178e0eb41b989f4875b2f0c3e18bc709e603dc5498bb30b923f521d4c7c3178e03dc5498bb3112e1b3a1b9c009148a03dc1b98bb28737171495e403784c600da163c30d15310ade16382b681fb1c8407e410b82160ed21c0c0ab08390de629484b6869322a40be4347800209dc13f8d8682e705cc18242db85b6220a19ad1a30e0e24aa18cc0a722e90c4e1b091ed23ca128a082c1051e6e0a347c9410584f209fc7ad40fd86de1a2a07cc0f91a760a246a340f985060a346c3400781fa001c08280f91b710c361c883ad15510b6e15e8374838f0b6c7de40fd81fa071a184cdd50612091412982671e590c261228dd51ba209446e542e785ce0a241468dce85cf37d41418dd685b70a347a442d785ae0a1c18942d786260a2c76d42cf9d060a24735408f811e0de2082c10508ea)) (q (ReplayFast.packedGroup 6 0xd8a039c0eb0066058493f92090d421a140df8072807f01f43e687d510ca00cc01f83ef030200ac341815083030eec1df82ca807f01f43e687c300660f7c1aa803f236e00ac07e82d7050a0de20a6c07d01d600cc24e814d05ad05461f78365110e0b2a0a6c07d01d6127401991a3016e1f5c1f283eb029a063c3ea807d0f9a1a0c3548865060e12cc917875e829b0fac2e087cd0f8605340698307034e03dc1b9414d806603ac24e818f234502de3eb807d01d600cc0a685c10f42127424b85db23460cac3418151241208b43e187d506b221940c082cb06ca348c1f781a7035a00ec05b80630ae629b454091691521069e19580d3060e069c1b9839d072905463d7904e829b00cc0a691a302a207261b78d6082a301f40a6803323461a0c93f8161039d053603e8b8301d6125424d814d00661bc401582370706348c404882d0f3607220a6c009006616ac2dd814d05ca00ac8d181fb02a20d341a982c885cb16f42d885b70b560db496842b985ca402a03ec07d05710bf63c48fcc83b7220c0ed8a4285cb0a3421e42b98066190c172836d06de38fc05280f90bd603c40229107111e002400f85db05710b9601982d4859b17b423742b584920ca2159ce831d021b54742422d86a208b2155c0590e610a9636a8e7085172fcc00bc0591531005600a8017249209c213dc129068106e601d81b8843f0a545d240fb864603ea0b9c4ad0675008606c817c80230d5c10f8011004205ca13cc67f0f1d09b614e829b13f506c617281b084bb086410e8642838f125435641a5838e0a241418f64834706940d1425b80821ffa118c8230461093e0e282ff01d109363c38fcc848b1c4438383d2848716f4968423193aa02e4570422b9216322a114c357073e035a10dc20d0351084610781a88323441c07840dd808e03720c5c033202d054e414883d104e211c21c8dc30d2e054a0b0c18b050e0a2c69d407b8b220d443ad837f0322035c66f823080f301e41a1807a810304a4156403186563142002d025042200c417c82fd05e6001402dc64904550016108803105f2158417e800480af015c67c828919c9015e143828f1b0d00c60188653013e15542af808108a6115c02b805b02c2339410d828f000208a46c34161806202042aa855f08a6115c329805b0e1e0584156813519ae0a3c1278d2e82c315542af808108a6115c387805b055603ac09a8d2f051e335a02bc057010302040184057850e016c2af855508ae114c0b0805704520a2467c42298e024842018c2290062016c2af855513e2115c09280c8845300c402b8d8f068d058613b800080af016c69f40318422016c217855f0aaa093422b84530452015c12d8031048a1c0412140318a460a1c68a81d10e6200c40b0425b99fe0a1c6c6405780b6148c1148c030aaa157c12684570c92114c38780571b3a33fc23b824f1b4d015e11482110aaa157c126845308ae1c3c02d82d3085e096c02b8649049d096e66a8cef048a1ab43c885f6848b148c2d2832b0b6a1e8c67c879516220e4463f42298aaa157c12684570c92114c02d822908121c3c12e824500b615542af824d08ae1924229822908121c3c12d425d99fe096e02b824f9a9609f40004229852208a41438cfe82c30dec56a403186b6148c39882d319ca363468a8d7d0b2e00c4422884b0fba202c2cc81611aea0bbc15e8d77067a2b12126c8c100ad090e908822484531024143824480af16d42d287a30452090c02b824d051e33fa121c52316220e4c39842298b6a16943d18523045209341958242849b015c147824599aa14bc67742438a460ad2108cd3d042108a668c81d119fd08462aa855f20e6115a103c20b0a1e081a02dc2110a0a141c2d985a50452129c02d864f0436000434186368453084424a85050a0e016c2fe834680b7016c15642258002086e13e827719c908462af855508a62e44228420986561b1a0fac0f7059907ae13c8cda83bb09f41db41b789ce13cc4ec41a5850e1972044c0890639068e32e82771cad06761ee8e5a83370224733416393a6280407b805902c5063e8ff81aa831733941418cda8303060414582871e85060673282831c8101ce039828703021b6c1458f4e83030a2c7a4407387c21b7436d8072829703c40ce814b01ce03a20aac16f0655050e1fd827d04f23922097c3bd06e104365d483891711036e18282d901d1035600082771afd031e8c6835c81130a1c13b8e5480571f54015403b84ce0352015c385005600cc8d1879d0d5a1254289803b0f861da4905817d00cb1b9c36d810c80570e14019823701b61bc409780c70faa468c03287d70286108432280c9093612541f284b50d4a030c05180e5014e055418381ad08aa144c044802a82ab084481b822d082d050e01991a301921254289849b007a0114894830701a62f0c3e682af0111031e0978065070a00cc8d187d501b608dc37881b5084200cc8d1812f00ca06d431783850faa039406d82370de2050c3cd86a5018d050e072815523d6029c0a1415580660fbc3d8903706ce173c09e412f806601941c291a30faa039406d82370de205541f7812f23d616f43d8879b027240dc1b383010451055606d87d7041104e6072822f0ff61aac3cd882c825f0c1c114410d8ca209e47a7406586aa00cc03240f1860e06da06dc0db01e20d5418340f18faa) (ReplayFast.packedGroup 6 0x134667813504650136042892b0f361e7434f81eb23461edc02f80e9076a133408280d30232119406f878d20ba013405481f08233099404286d30f6e050a082c0852346099402f80e90ee21dcc1c6839715ce13b426d8adf15c6435c08c8ffe810b0994042878702ad0216042805f0c8603a41da85df0f461dac39d876d04f604140ba8260810b017c06086d304ca03a41da86a50f3a1e6c24a849b02ce1bc411b8513027209140a281710cde034c0c287710109059e132848b092a1e6c02f80e9076a177c094838d072e0cb4573816715c6136c2304167818248042af816680bf03a413287b70bbe07ec351879d0f3608ac02f827104da05f2138c2e90c8d08ae0fd86a30501017e02f91a283f7099414687d3119a0ed4138828d0c861bec00a87990d1e07ec3e982650456110a0fdc4650d8607ec1fc428d8c860a0613282ac84e30994138849525ee190a138c26525ee468a0f5c00104fa07aa132c0e9070a1e74033803501cd098617182e11d8209fc75c424586f2052416c4235874e4962115c8cf11c2016426e8a9e805f094c01741fd85020e8a0edd15f2281071e01982a681f70bbc07d419187222bba0bccc0b09a630120b5c0331c7e1924134876f0ed2012c15040658f8a0e444f2402b9a5600ac3ce91a30d06052c879405f8de208dc8f5403b814a028c3788237105900ae3ce814b008a34ac3258b830d5a0fdc87987ef038e1bc411b85130936127433f838323d6029c0a487e3046e1bc4015876d0ec61dac3b4862f00be482c01d806511a900ae015815d83fa00fa0a5c7d50f921bf418f413d86ae106207ec20d00d903c6105806c815f0a9c05780331c7d036e073813c815f0e1405280ae819b0e5c1cc8b16815f0644033c3eb007d005600a8067015e190c0078cc70e2502be71f80678faa0a9a00ac4cd002a091471f40158e220052012c355054d005632180a501f217ac88380c9096a1f6c06d80f1092608d43df80fd0b7e0db400a834b03b5003e3b8800e802b0b443108270801f042c00789f101e2052c02287d50f7e1c343e485eb0c8603e400a91c902f20bc405780b10602190c7f4836504563d1200ac6710cea02940b589f101e20114085814b0fc6009407480e7002a0db4132888e804b0294180888f04c2176c0ae836d0199003e01287d5001d009633a802504d241cc0258303057a0a32007c675004a09a4839800f0d3500963868e3e801f19d4085867104d241cc007804b0582019c15f870d051a227c02b836d058a009434685bf0e1640943e484a30fa61782115c30d058e0e7411542bf857e0aa419d42bf8e1a0cea146c28d0e1a0a34152c03305510a361ed833a843f300c37a80b91fba087c73742858122085213ccc7b18ea134460141d389d620d20b8c17103a605e2132c15d04c101461058051041d097e764828d1d750736325825e8037006c8af80cd201e07342df425f8d061aa2111c907073a0e4c57441438d9a050c16f8391069104fe25788b5072201641118c87076204fa101c2970471080614782a483f71ce43a2802483ef0dd444141f584be09947a641dd850e36d20e7c289051e36c20e4c27f1f110676144827f1d89063e0ce818e837309dc6f541a79d8e09dc76441a1833a190c19d85cb21f20a2413b8f9d0a5e3b1a0c7c18f1f8d067614482771f49066e49d8795031f09fc7c841879f1209f4735418183ba06720aac0470c9e108201fc18102aa00cc01f81810bfa05520c0c03301a205546c784c282ab00cc0aa808981120a1c13e8ef482ab00cc0a88325029a0b5c0aa87d50fc905563d088e882a3335c1438d20829b053478482871c6905361478202821b0bcc90f4035806a363c01040b7890e123418b8605000a44aa01ac021204a00d2044ce2504ee389a039c089033500d6039802100660bcc0758035016e0cac475816e816f176c0ef407381d6008401a918d25e6433c1b08033075a055201acd2b0e3e0bd43ce925b06c2249a010c033006a00848d18e3f0d061e740394021806a1c7c0198021016e1e743b683ef06362e0c01583c3077644b413c8378816f00cc03680218faa008203ec18715460e746264021804200cc0758643014a032c02480c9066e00d43b4810c804300d4019807d0c8617ac07c80a5016e0dbc1b6802104dd04360198241034a0fac05987d7001207f409182e708aa10ec0dc8b97150e2e5451f8b251aa215ec0d0900080431a2401040b7806601f46698642804300cc3ae87690f861f54010407d806a1c7c019879d0c96127424d849500fa09cc378802b046e07f425a82d1016e20b43fd83830f8e1c7205bc0f704e600ac0fe803307d618bc3ce80a3042a1da41008033057e00ec086407d80fa0b940e5802a80fb00d43ce83e524e201ce3ea90f2807f2e0c036403580fa03ac01980350a46176c01f83e5016e17c40fe80732346126c50a804523d6412c8a485bd21e901ce01f80b707ca01f407580350bb60b940a6904b0aba01ca05bc03500fa00ac05b814d85ca03ac2ed85230066126c243927f0b7e0dbc2f440b78056072401a807d01d6176c825855700561a0c29181ce80e748bc0fb4035816e1f5c03e80330f861f343ea817d10ca053401f83eb00e600ac8d181fd006a12d48e4830703ea0dca039c3eb0f9a01f43ea90790f8603ac34182e501fa413c039848b0816)))) (q (q (q (ReplayFast.packedGroup 6 0x8420d7c0090435069e00483c8828300240a041578012055a0d0c009035d06760048426833700240dd41938012064a0cac0090671064600488b6831300240d94185801222ba0c1c0090e4501de0048076812700240494177801206220bac009058105c6004820c82db0024105416b801231c20b3c00918dd05960048a0c82c70024571415d801232020acc0091885054e0048c7a8293002452e414580122b9a0a1c00915c104e60048ae8825f00243ec411d80120f3a08cc00917d904160048bf281ef002463e40f1838210e40d140ef8576019a075c00901e1027e0048061013e0242074c009095e0f3408d40e780122b4c1c88c4e81b7139c6b791e9073503363c080b10f6614046c540b18012235c469409f91760ff41554017802e00243e088ce802f027c004801681530cdc036409f8726060a04cc00911c1025e1979070812323d40048bea80fb0024107406780120ca2031c0090515010601e80411c7d01860048ae100b20ce202ac39d00122fda026c1ab04de013400a901f1c7e0154095800f0e2501560d5806c809b1f242254043801248c427384ed032100fe00480a880770794890402f8012233a012c055005d002e004803b0ca60bec1348cdf0016009419d879d20f21da411d82b4804b00ec81280250bbe1e748af84a6804b00ec3298269001a34ac3f28769203e009201dd1a31c7e1e740e6403580120834044402580120094111803305123a2c36e8e888067084c1008e6e804b0a1c1478ec903a20c3c011c0091531008600480b080372034004c02500121f5c011801b004203dc1ba8371212a1f3401987e5204a129a019c7d70046002400d802101ee0dd484a80910a1a4aa2015ce8d051239ca004c7d50036409407587d70046008407b837506e2033404880090066019c01f802b1eae22e469a909f0a7605ac02182eb006a025c031402b807e1f5c0118033013e03ac010804d00ce006c81280f706ea0dc484a87cd01221f0c01580350262047c01d80630ab208f415b824900c1018e26581d88077027c2548104806b05f407587d70046006c01080f706e2198406c402b8fae006c01080cd0c9202641344021803617f43e6802b0042006c0488033007e1f54095817d006a19ec8ad82a301b100d601087d502fa00cc015802502361f5c011887b06e2027c033801b0122002482382f505e600d4919824b0656068403e819b00c603ba01ac7d7004600941b882c310f6024401f812b0faa00cc10c816d0d9a27c406c402b8fae008c01a813880431f5c011812f006a1f5c01183bd0036011c10c81770cc61e241bb8091007e04ac81288de80371f5c0198025007e02440158e3f025603e4321803b014a008c13a80910012019c010909506ea0bfc447849f0ff2006c8e4402b80ce0084127802b01b5027e0ae80908077009401180e9007e02440048067004242541ba803b01ce071471f81750a6e42e482f4091812200840338033049e036c0158e3f008a0bc2030c32b00c22a3c5488a8114da40ec5454091806602443248269023a02661aa87d70ed20462048c09f028602443ea902508c600943eb80f7004607dc84a84a6812302440a1809f023a0d543ea80990492010c0a2853b01d6027c08e8355004a1f5c07b82db08f202120a2c09f012204741aa87d50132231c124409981d602440a190250fae4ab41ea80808123050c04f811d06aa00fc81287cd0432010466f860f0c9e194c32080250fae1f0c3ea80f7004607dc84a830322e2129c0d6929b23a23dfc048809902ca10340a289df043e052460c8bd5165245ac5d74149853a09ac7ee8fa91f620c2c5be4145828a0cfc4e78825052a08e20a2cbd507e6080a0a1c5fd013d0416124924e813f1f3401287d70286027c019811d00460dc41798d8f01a6046c933818f204a21ec0ef89f10faa1f0c0be832b037a14bc08282a312761b547dc4143804603dc1b84139804a0dc208ec7d723da033208cc047009603dc181410b9c4638cc7178e351c6e383c6d5815324a1041614e8162809b00cc02f804c810b145c04240f7819a0bd41798033006a409422d8194819b00cc3e680e9019a03a407b832b23ca019c08e40f7820a1f341b08119021603dc113845a823343a43098fe301ee042e06680e8820b009401190950805037e06f81b91be9037e13f82891bc5034e0ce81a68137073c6fa4085878a0206040828f059d02067de82871d05017e14782871f61013673382891cf1008e3e681590f9a008a01dc1c50056039a012c3e5007d0046008804d004a019c01a8216804b0e14008c04d0e7a017c35287c90f360044040808480230214026873d00be126c91380250022042a012c05f0936489c24a87c90f6e05f43e5804d0e7a1a9434f8109013600ec09e91c9060e034c012820f0985034e0a2866f030a144c09484608077013402f809b0936489c24a87c90f6e05f43e5879b0e7a177c3b8876f060e4724022803b220e1f8c13d866f030a144a01dc03b017e4a8204dc69f0d4a042424d9227092a1e6c39e82750bbe034c3b88673060e01a48e480450a4e029c04d40d38b1a04f422a8451007a0a1405f8810810309d42948081027102a60c2880c810b468c3e482a8810309d40a483790609017e3e48643125602044b2404d80be1edc026817d0d460cd44658642809b1f2c02f80852346) (ReplayFast.packedGroup 6 0x17642ee85df05ee1a5c601814b003617742ef85c10ae601bc3d0879f029e00c443390f9035100ae01285d90bba177c3d08e3f0f3e43e401580690f92006c01c8e6f05ee1a5c030819d0286300c297929c807300e43d085dd0bbe020401285d90b820a2403287310286051402d9165012221cc27e8853216a058a032c7a1007201d4032814c80eb1e842ef85dd0bb2009471f90f900d21f2400d879f00561704296852f020a01be02c9165200221bc439819d0b3a214c31c40699cd20a2473f4039813200942ec85dd0bbe1e843cf8e3f010204dc01590f9033e1f2428d8069051239a4033806f089e021c66f8d3d1cda183c01c8e6504a2392c116823e80df0a24734858f033e36648398649007209a40b481de80d317742ef87a11c7e43e43cf802b0bb239bc73f829d01ee04e41238c190ae614bc80040258f92009201cc2ef05f2398c01c8e1a804b177c01280c90bb201a404c82990f4204dc737833b1cd617042d585a70b4a021428d82f70b1e47dc71380cf02e2362c066818d0d1224740e14069804a071a02ece7d1b663a0422a8166804b177c012805d025204b43d08003888234fc001405d804a1e841c880690296006c14d85df1a7e0174035c1c919f901a6007838d034d017609580d080b744bc298814f0e4a0172012c14b0bb2177c00d829b004a0bdc019c05b0f4239bc09a8e82804b006c2ee85df0066009460180650d2e016e3d08e348067006c1c885dd0bbe17042d5806900664b340708a9d07222a8400d869707224594439887710a6226423e847f22a2024422f8349120a0954071815680670e44034829b0bbe16ac7188e270f42048471a81f303de1a5c1d081990292025c5614025a2ca21d4407857305360e442ee85df006601ac7188e27004a1e843cf838d026604840d492e51c6a38e40d390f9062a1a5c7178867033a14bc10682f923fe12c402d901f0686042a035c5730066067c012c29b072217742ef8e311c4e1e843cf838d026606a49728e35034e36ac87c83150d2e219c7178e2305e60be4012805b1c6500ce1c880330bbe2a72034c0650ae6177c3e4801b00662a72032c5d90bba00c40a780650bba2a82032c39102a6016494e86c4806317642ee8065006201a41c8805902a501a601881f90bba177c0328c030bb22c34398895900661f240cd40338b8217ec43b88990d2e0a6c8a88033032d00c62ee85df00ca300c2ec85c102da00c458687310bf621dc44c87c900361a5c14d91510dde00ce35986670f420acc09a80328063177436285d90b820e440a985fb10e20e1c0188397078e17743db807b02ba423c0ac40658f3e017409a8e871c3a1e8429783d3204a39f202ec5dd0bbe1e8471f90f9003101160e68aa6803f190c097851300d205e2007ce3f0c86003c17380a5044e0852007ce3f001e190c05280490196123c0a5801b00421da400f40218c8638fc66380d8803f38fc0078643014a0124065848f034a03e40ba805d0042126424491010296006c18080670ee2090437081f4801f0174010817502d6007c007801501fa1d94022400f803e05ac02e80210c8638fc0ba800f025e1d5c022877106020d941b68520808b01ac1118241011a059a007c06b0446003c1908228803f0194022801b003e0a5c033404580d6088c19080a8803f01940b5857f057201ac11180f91c7e060c00f825f00de14bc104401f8b1205d402291c9003e47f40a3834b0ee2473c077406f82d601ac02e80211c7e0c1418382bd00ce01b40878075025608f4157809080cb05ac2bf82b90446190c71f80a50132441c00a8065060e097c1ab852f041201bc0334183840a01b202ac39100a905ae035822302d601740fd81750ed2023207ec12f01fa17bc0c14115839603f2046c02101f2190c71f80ef22c6115404684850a06141c2498381025e060c07e408d8c8638fc05280c9111e032c19b81150a1e023468780ea83f701ac111816b1c7e19dc22a85110a0a03220b5c09108721da412040a98456024202ec6431c7e0294126909d015202440b582230872090439e86431c7e029412690a300b905ae0fd9133214502a63218e3f014a0934054804901961cf485140a98e7a01ac16a816b015211543218e3f014a0176447805c815302a471f416b9c7e03e40b584850a06141c68d80fc82d7190c2ef816a845710e421a82410e160692114c09108720902113c12300d9088e5a5828916960a0c7b1421f887610cc702827f1bc9086e7d984391f75081e2178471040d083e052820e842f04d40d44179866605e2108cb830021019604c8299053a04e4032817c818f16b40ba80c683f7012421b81fa841f0bf4126812e841b0bcc5c941dba1f6076a105c00900e5081e193867882ff16a433f808302fd080e3d0816081ef0a6414e80f68403177c12687a283fb078c01a413780fa0532062c0c506d5046609b84bf013100be08c84e1005d07ee801864281cb400c06580e50d5a029e37882370f36029a0c9c3f51f6d05ae8af849e82cf10e40484161a34649fc0b088e882cb064c0b3816509e605aa0a4ca330722052208cc9030231002600481fc83ef002413c4065801201920f8c009046904fe004813e81fb002407e4051801201420f5c0090661077e00483a483b3002430641cd801220520e2c009045106ee00482068373002411841b38012)) (q (ReplayFast.packedGroup 6 0x6a019c0210c9e337c030806300ca009430a80210f36024400680030276070421d8033009e10dc05b81e30f9605b2032c0910042193c012852519be056c078405f9f76017c6f94061804a0604001806102f600940c08021000605d4032828719ea23a2032c021004a000c6c188e880c723ac0104061804200940c088c124221c140eb405f886a3ed202dc0930ce6020a015c51100a5008601280210056010c71f40398a1e014a015c025004200a6015833a80430034012812b0052008406e8642804300a4006812b01ba00a4006812b004a00e40108cc70c6a006a01cc029017e1da41004029801a048c0958025000600e401480a5049a34fc06587a305ce0124111843501221da422a4029804a003433180030c860d1c023805f02ae05d491a8781005207fc08e81f1023500a60128643008e0034065812b007200a43e4801a801b0094006805b01a1017e012864304ba000c3c38ffd06d2023a014c0291b2205e201bc75b0b1a00da02dc00d00be0184012805a80c3003402f80bf00c2018c39e820080c7003401280d080c3017c01280c1001a02fc03180610401018e00680250006190c0b98ffd02ad01868ce806c801b017c00680bf03560184006c05f001a00f406590031b1e009400180a6801b017c5c1800c801f003c00e400d801a01860318010801b003402f80250196011c261400d80be009400680bf00c20394031cd8f00bd018601287050141017e012814d004a000c02f808902a223a202cc059030a01ca02fc0250649017624686be80671154019809080a7096c134404d8be205dc05882430ac61f9a021c73d23e100ce019805d04fa379a019ce8104fa3e7a017c66900cd00ae001863d0f45006682e84652481005681282b0801f086410e8010800700943d085dd0bbe003c87c8003003200cc00a8091005e10cc015402f8442084a00ac5df0006003c2ee90f90f42006401780150b4e1764019814d022e133466f860f0c22359c0bc801b0f722532019c7a10bbe000c00785dd21f2006401780151a7e048c068402f899a115404880331a7e087c0de40198bbe000c2ec8019005e0242019c02b086a00c604d81cf03b900ae0348287051e3eda00cc00f1722192400a87a10bba177c87c8003099a17643c8806713e209a419d813b00961e7c0ed8019006607dc6018069052611cc73740158f4217742ef800f21f2000c26685d90132032400a8091038e04dc3cf858f00562e443248453084603fc97480188057026400a80910192133487c81c7026e163c22a84510ad604f469e401589de13940ca400f8f42000c2ec85df0f3e003c04c80c9035e06cc00a816503a607541238391036e0652007c031000617642ee85df0b4e00ac71f825d001e190c30386630222048c05287e305ce012411184350122359c0bc804d003500c601887a100d900c63d080030bb2177c2d3802b0f3e02ba015c4cd0296006c0bc80292282359c6c88113085500a6048804309c60652001c003016600ac3d080291c7e085c0c54029805600a40188135031500c63cf8003005600a4018828f0f420a1c2ec85dd0bbe1c4402986670c9241cc134804b00361bbc44e887900be02547a382090292459405d8a3880bf17742ef90f90f220bbc02f4053805200ac388801b005600a43d0800300620a3c2ee85df21f2019c029806101f6372479182531de101862ef85dd00061e84014802b00620a3c87c806700a6098c3c8805f9e4e3c7475986571e19014e45990db012100c609981c6805317742ef90f900061e8401585d900521e7c018813101660532014c00301661e843cf85dd0bbe43e43c8803300520532019c287051e3f1c7db80b30676006476481d105da057c0d387311f520dec1778ad50c820d941eb805e80531f242d485ab0bbe17742ec800300561e84059879f0066006c07990f9051e0a1c7db809b00520e4405d8061032a300c0b681a10ae6067c320819704ce01fa014c003016617643d0879f050e0a3c7e385dd021a3ea416e802b0b5216ac2ef8033023e3a8404e809b00a61f2400d80f321f23edc31f85c10f22069c17c864100c62c343988d9f0051018e00d80f30c7e000c1478287005617642ef87910a5a018c1fe809109fa00a40a280db0f6e0642014c71905ba00a403c87f110d21cb2031c195017a10e40cb403381660a1c04d828f21f2026405a81b915fa02e407a838d06f600645598ad11e123a8403b83d0806302cc05a8afd003205040a6402b8f42000c0598081004b052c15240038bb217742ef85ab004a00ac064800300c200cc3d08039029604949658031003615742b6869708a6027c7ec40338bbe032409588390f42177c03140038bbe00ac06487a100060494093803880071e842ef802b0066032403280390252000a032c7a10bbe03242ec85dd025620e40688839019204ac89c80911a7e029417380eb0446032c21c81b50ee20902019c5df0056032401987a1007204ac031c0d100b734fc0364039834a34fc1e040338bbe17743d080c9024a04b4094803108aa27c42204031819204b487c80492006110a015c5d9005600c40198171031638c2019c0250bb2018a018c02b052200942ec85dd0bbe17042d3814b003600c43988143028a459434b887310ee214c44c847f08fa1bac22f80910d66450c0b1403180560a44019814b0036) (ReplayFast.packedGroup 5 0x1e6c83180090a2e1b2c01081cb221607b4105401b8036006400780250f92484430a82250006193c355822f0d021e6c83180090042072c01385170d964b0c0f68058804f006400780250f92484400f801a8043006400780250f9248440048035003f1804044401b8032003c01287c92422185411280030c9e1aac11780090132001c97181e30f9600d200cc00f0f92002404c8025067600c400c90fb0f6e006c0408103020e39bc73886d702f9006e007802500360076300814c80371edc001800f004a0cec00c80ab049a1e8c3e4800901261cf41b092ac8033003c3e480090132009400384bf0c0200643248655255900660078009004a1f2404c8007097e180419d80190b7602b480f86ca8033003c0048099004a001c3e484bf0c02146c04284230bda015c19d800310d6031400780090132009400387c9097e180428d82190006016c08492ad06c21cf409e807c801f002406480470f92002404c8025001e47b40ba801b0f361254061914902aa028c00c800501aa024401f84f10f7605f200dd1ed02ea003c004802500060d1c00d87990631006e3e480090132000c3d1878100360a740be401b804a003c0c791ed05a6011c3c8801b012245bc8128193116617dc17c80d28037003c01280df0f92002404c842f00e2006c0ad848f0a4a01ac2788a4e8037003c01280df032610e44f881bc801f0024471400d8192002601080090dfe003401080090c8a00943c8800f23460e3c1349025083e0b4c01381a30f3a189c0b7863f0e66229c4268405040e101a007c00300420034012806302c100360108d8f0042002400e800d0dfe0c9a006c021001200340958111003a003c4458645098e1a0437f86aa801f003c37f801a801f003c0108009003a00340958645004a1b4c35584810d061f2c3db801e803b0844010400980420034004812b024600ac31d849b068a01243268259005a1594212801d0b02000c0bf9234805700340048123004a04ac015827708aa0244010802f006600e421a8b831f3d00e65c18f9a8067048c13b808a805f048c13b812b08aa0244017843308762e0c6f2402f824604ac5c18de680571154048802b005e086c6f8402f886610ec6f7402b88aa017c0484009804a0024001816100410026010864f19be00bc010864f005600843ce8033005e00943c880390a0e48440e0800903460604313863323f2012c0b78515109618241c782d30e65002601080250a0e484430a80050006193c355822f0d020eac006804f00ba1114224836120fe06ec0ec81e7039601cc3ad800880730084017864f00a500ce01780210c9e00e2017c091004201840198705005e))) (q (q (ReplayFast.packedGroup 4 0x64003802b030e00740f484df02060ddc03980e706be394200cc013002a003c012800b06761e6c11286150012005c3e48019090606fc68d808902ae180402881e503c2146403980d7006e04fa009c015001e0094005833b0f36006434f864f044a002404c80170f9205f414e821908ca417468d8157003a13dc00d8109038a0d5c0c685910076012c16681c30025007600381e3005500560058025001e00640048035003a13dc2328014803b00d400f809901da001a005c019001e002404c80250006002c0108761004e1e8c00e814d000e12942518ef911060dd417a83608043002c0048099001e00940168601004100b691780068057371408081031c4d009e00c800f004a1c5c126860101560462005c019001e08643e48009004a000c005802700561e8c09b878511b61c5c292818d0b2219540ad8445021216ba015c0270be2002404c80170f9205f414e8019001e0094001879b245e001c25f804d090607942df829f12523392013c00f004a00240b88119245e053200bc019001e1f24004802500061e043dd800b0f46005c01a8171004348bc08c401b80fa022200cc00f0f92002404c80250006006432792110d561854112822f00361eec010800703fa4b8a010c01b0f76006400780250f92484430a82250006193c355822f0d02) (ReplayFast.packedGroup 3 0x2e4402187a31ffa1e0c107818f000a05f4116829d01d2063420984b5031206b416881b1060607aa002c7cb0f92000c00080430f46083c004802500fa0342000c0010c9e337c0034001804a080c5c18007007a00240128003001a1a8c00884950936122c063815517220014000809104ee16dc2da8d7d1afe10cc12b40078f96002c0038009001e0844064400f801e1e1c0038009004a000c07c86430bd6004c34681150b7d004e00380250c8617ac07c800f0006197a007c007004a0b540058007001209cc00880c88017001c012800302c238fa003c017001e1f240048099004a05f414e800b067607043cd80150026)) (q (ReplayFast.packedGroup 1 0x600380250002000c71f804104d2000401280031c7e194c00080250052000e00380250002010400482f10f96000c00087b70f92009400380090132) (ReplayFast.packedGroup 0 0x201141c9802300aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25237 : (runProg 6 (evenMask 217) (s25237,get4 s25237 0) p25237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h64 h78 h84 h87 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,(R (R Z4821 u23 23) u87 87),Z813,Z813⟩,⟨Z1746,(R (R Z5559 u23 23) u87 87),Z1746,Z1746⟩,⟨(R u128 Z2481 128),Z6859,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z167,Z3767,Z167,Z167⟩,⟨(R u22 Z1105 22),(R (R Z5076 u78 78) u84 84),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1969,Z5778,Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z7022,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z365,(R Z4156 u78 78),Z365,Z365⟩,⟨(R Z1355 u94 94),(R Z5168 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2085,(R Z6108 u16 16),Z2085,Z2085⟩,⟨Z2878,(R Z7328 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z521 43),Z4508,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z5358 u84 84),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u107 Z2270 107),Z6472,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3134 109),Z7553,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z4884,Z883,Z883⟩,⟨(R u43 Z1789 43),(R (R Z5583 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R Z6917 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1220,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1220,Z1220⟩,⟨Z1991,Z5821,Z1991,Z1991⟩,⟨Z2772,Z7114,Z2772,Z2772⟩⟩,⟨⟨Z389,Z4220,Z389,Z389⟩,⟨Z1385,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6246 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7385 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z579,Z4588,Z579,Z579⟩,⟨Z1572,(R Z5399 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z6662,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3198 128),Z7619,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R Z4946 u84 84),Z990,Z990⟩,⟨Z1862,Z5662,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z6936,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,⟨Z1284,(R Z5129 u78 78),Z1284,Z1284⟩,⟨Z2032,Z5982,Z2032,Z2032⟩,⟨Z2816,Z7198,Z2816,Z2816⟩⟩,⟨⟨Z405,(R (R Z4372 u23 23) u87 87),Z405,Z405⟩,⟨Z1427,(R (R Z5233 u23 23) u87 87),Z1427,Z1427⟩,⟨Z2206,Z6320,Z2206,Z2206⟩,⟨(R u124 Z2987 124),Z7420,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u45 Z622 45),Z4704,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1605,(R (R Z5516 u23 23) u87 87),Z1605,Z1605⟩,⟨Z2329,Z6761,Z2329,Z2329⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7678,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1006,Z5016,Z1006,Z1006⟩,⟨(R u45 Z1904 45),Z5748,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2613 113),Z6969,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z335,Z4076,Z335,Z335⟩,⟨(R u30 Z1318 30),(R Z5149 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2060,Z6050,Z2060,Z2060⟩,⟨Z2852,(R Z7301 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z485,(R (R Z4414 u23 23) u87 87),Z485,Z485⟩,⟨(R u30 Z1471 30),Z5312,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2233 107),Z6420,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),Z7465,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z751,(R (R Z4770 u23 23) u87 87),Z751,Z751⟩,⟨Z1659,(R (R Z5536 u23 23) u87 87),Z1659,Z1659⟩,⟨(R Z2381 u78 78),Z6802,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3321,Z7843,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z825 u78 78),Z4857,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1768,(R (R Z5566 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u49 Z2499 49),Z6870,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z178,Z3794,Z178,Z178⟩,⟨(R u30 (R u22 Z1110 22) 30),(R (R Z5081 u78 78) u84 84),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1976,Z5784,Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z7027,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4168 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1360,(R Z5173 u78 78),Z1360,Z1360⟩,⟨Z2089,Z6124,Z2089,Z2089⟩,⟨Z2882,(R Z7339 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z532 43),Z4540,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u30 (R u22 Z1528 22) 30),(R Z5368 u84 84),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6480,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3147 109),Z7572,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z4905 u78 78) u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u107 Z1827 107),Z5597,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),(R Z6921 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3854,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u87 87),(R (R (R Z5114 u23 23) u78 78) u87 87),(R (R (R Z1249 u84 84) u86 86) u87 87),(R (R (R Z1249 u84 84) u86 86) u87 87)⟩,⟨Z1995,Z5843,Z1995,Z1995⟩,⟨(R Z2782 u86 86),(R Z7175 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z393,Z4240,Z393,Z393⟩,⟨Z1407,(R Z5204 u84 84),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6264 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2963,Z7398,Z2963,Z2963⟩⟩,⟨⟨(R Z590 u16 16),Z4608,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1578,(R Z5410 u84 84),Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z6713,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),Z7639,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z994,(R (R Z4968 u23 23) u87 87),Z994,Z994⟩,⟨Z1874,Z5671,Z1874,Z1874⟩,⟨(R u113 Z2552 113),Z6943,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z3980 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1301,(R Z5136 u78 78),Z1301,Z1301⟩,⟨Z2047,Z6006,Z2047,Z2047⟩,⟨(R Z2835 u87 87),Z7234,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4380 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1442,Z5248,Z1442,Z1442⟩,⟨(R u43 Z2216 43),Z6336,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2992,Z7428,Z2992,Z2992⟩⟩,⟨⟨(R u109 Z659 109),Z4729,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1614,(R (R Z5521 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u45 Z2333 45),(R Z6775 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7691,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨(R Z1068 u23 23),Z5052,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1925 109),Z5755,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2647,Z6975,Z2647,Z2647⟩⟩,⟨⟨Z348,Z4108,Z348,Z348⟩,⟨(R u30 Z1324 30),(R Z5153 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2064,Z6064,Z2064,Z2064⟩,⟨(R Z2861 u64 64),(R Z7305 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z499,Z4422,Z499,Z499⟩,⟨Z1506,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1506,Z1506⟩,⟨(R u107 Z2237 107),Z6430,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7483,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z758,(R Z4791 u84 84),Z758,Z758⟩,⟨(R u128 Z1669 128),(R (R Z5541 u23 23) u87 87),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6813,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4863,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R (R Z5572 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6889,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3818,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1201,(R (R Z5087 u78 78) u84 84),Z1201,Z1201⟩,⟨Z1983,Z5791,Z1983,Z1983⟩,⟨Z2734,(R Z7054 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z381,(R Z4184 u78 78),Z381,Z381⟩,⟨Z1365,(R Z5181 u78 78),Z1365,Z1365⟩,⟨Z2094,(R Z6172 u16 16),Z2094,Z2094⟩,⟨(R u128 Z2886 128),(R Z7357 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4556,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 (R u22 Z1533 22) 30),(R Z5383 u84 84),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6548,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3158,Z7576,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R Z4912 u78 78),Z936,Z936⟩,⟨Z1840,Z5611,Z1840,Z1840⟩,⟨(R u49 Z2523 49),(R Z6926 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R (R Z1253 u84 84) u86 86),(R Z5118 u78 78),(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨Z2017,Z5871,Z2017,Z2017⟩,⟨(R Z2786 u86 86),(R Z7182 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z397,(R (R (R Z4258 u23 23) u84 84) u87 87),Z397,Z397⟩,⟨Z1411,(R (R Z5224 u23 23) u87 87),Z1411,Z1411⟩,⟨Z2176,(R Z6280 u16 16),Z2176,Z2176⟩,⟨Z2971,Z7406,Z2971,Z2971⟩⟩,⟨⟨Z605,Z4636,Z605,Z605⟩,⟨Z1585,(R Z5417 u84 84),Z1585,Z1585⟩,⟨(R u109 Z2321 109),Z6719,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3241 128),Z7663,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨Z87,Z3654,Z87,Z87⟩,⟨Z998,(R (R Z4977 u23 23) u87 87),Z998,Z998⟩,⟨Z1884,Z5711,Z1884,Z1884⟩,⟨(R u113 Z2556 113),Z6959,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z304,Z4010,Z304,Z304⟩,⟨Z1306,(R Z5140 u78 78),Z1306,Z1306⟩,⟨Z2051,Z6016,Z2051,Z2051⟩,⟨(R Z2839 u87 87),Z7272,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z460,(R (R Z4388 u23 23) u87 87),Z460,Z460⟩,⟨(R u124 Z1449 124),Z5267,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2224 43),Z6364,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),Z7432,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u30 Z688 30),Z4745,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1623 u87 87),(R (R Z5525 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2338 45),Z6783,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3306 128),Z7754,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨(R Z1093 u86 86),(R Z5060 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1943,Z5764,Z1943,Z1943⟩,⟨(R u124 Z2659 124),Z6979,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4128 u78 78) u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1336,(R Z5158 u78 78),Z1336,Z1336⟩,⟨Z2068,Z6076,Z2068,Z2068⟩,⟨Z2867,(R Z7316 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z506 u78 78),Z4454,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1513 u94 94),(R (R (R Z5335 u23 23) u84 84) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),Z6438,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7507,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z773,(R Z4797 u84 84),Z773,Z773⟩,⟨Z1678,(R (R Z5545 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6823,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4876,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,(R (R Z5577 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z6904,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3829,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u22 Z1215 22),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z1987,Z5807,Z1987,Z1987⟩,⟨(R u22 Z2754 22),(R Z7061 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z385,Z4206,Z385,Z385⟩,⟨Z1371,(R Z5186 u78 78),Z1371,Z1371⟩,⟨Z2100,Z6226,Z2100,Z2100⟩,⟨(R u49 Z2902 49),(R Z7373 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4572,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 (R u22 Z1537 22) 30),(R Z5388 u84 84),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u45 Z2307 45),Z6620,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3185 128),Z7612,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3599,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4916 u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1853,Z5646,Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z6930 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3881,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1278,(R Z5125 u78 78),Z1278,Z1278⟩,⟨Z2022,Z5972,Z2022,Z2022⟩,⟨Z2795,Z7189,Z2795,Z2795⟩⟩,⟨⟨Z401,(R Z4300 u84 84),Z401,Z401⟩,⟨Z1416,(R (R Z5228 u23 23) u87 87),Z1416,Z1416⟩,⟨Z2202,Z6300,Z2202,Z2202⟩,⟨Z2978,Z7415,Z2978,Z2978⟩⟩,⟨⟨Z614,Z4680,Z614,Z614⟩,⟨Z1599,(R (R Z5512 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u109 Z2325 109),Z6736,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3292 128),Z7670,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,Z5001,Z1002,Z1002⟩,⟨Z1888,Z5736,Z1888,Z1888⟩,⟨(R u49 Z2576 49),Z6965,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z4048,Z328,Z328⟩,⟨(R u30 Z1312 30),(R Z5144 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2055,(R Z6040 u16 16),Z2055,Z2055⟩,⟨Z2844,(R Z7294 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z478,(R (R Z4400 u23 23) u87 87),Z478,Z478⟩,⟨(R u124 Z1458 124),Z5276,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2228 107),Z6406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7448,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4760 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1627 30),(R (R Z5531 u23 23) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2358 109),Z6794,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3314 128),Z7819,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨Z163,Z3762,Z163,Z163⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z5069 u78 78),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1964,Z5770,Z1964,Z1964⟩,⟨(R Z2677 u84 84),Z7012,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z357,(R Z4144 u78 78),Z357,Z357⟩,⟨Z1347,(R Z5163 u78 78),Z1347,Z1347⟩,⟨Z2078,Z6086,Z2078,Z2078⟩,⟨(R u128 Z2874 128),(R Z7322 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4480,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1517 u94 94),(R Z5347 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2247 43),Z6456,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3108 45),Z7526,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z808,(R (R Z4815 u23 23) u87 87),Z808,Z808⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5550 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6842,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3401,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z820,(R (R Z4824 u23 23) u87 87),Z820,Z820⟩,⟨Z1754,(R (R Z5560 u23 23) u87 87),Z1754,Z1754⟩,⟨Z2483,Z6863,Z2483,Z2483⟩⟩,⟨⟨Z172,Z3769,Z172,Z172⟩,⟨(R u30 (R u22 Z1106 22) 30),(R (R Z5077 u78 78) u84 84),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1972,Z5779,Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z7023,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z366,(R Z4160 u78 78),Z366,Z366⟩,⟨(R Z1356 u94 94),(R Z5170 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2086,Z6112,Z2086,Z2086⟩,⟨Z2879,(R Z7329 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z522 43),Z4512,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1525 30),(R Z5359 u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6474,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3137 109),Z7568,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z894 22),Z4885,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u107 Z1815 107),(R (R Z5586 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),(R Z6918 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3843,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1221,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1221,Z1221⟩,⟨Z1992,Z5828,Z1992,Z1992⟩,⟨Z2774,Z7159,Z2774,Z2774⟩⟩,⟨⟨Z390,Z4224,Z390,Z390⟩,⟨Z1388,(R Z5195 u84 84),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R Z7388 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z586 u16 16),Z4592,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1573,(R Z5401 u84 84),Z1573,Z1573⟩,⟨(R u109 Z2313 109),Z6676,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3209 u94 94),Z7623,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R Z4948 u84 84),Z991,Z991⟩,⟨Z1863,Z5666,Z1863,Z1863⟩,⟨(R u49 Z2532 49),Z6940,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3886,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1286,(R Z5130 u78 78),Z1286,Z1286⟩,⟨Z2043,Z5984,Z2043,Z2043⟩,⟨Z2819,Z7200,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4374 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R (R Z5234 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u43 Z2212 43),Z6328,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2988 124),Z7424,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4708,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1608,(R (R Z5517 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u45 Z2330 45),(R Z6766 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7679,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1007,Z5023,Z1007,Z1007⟩,⟨(R u45 Z1905 45),Z5752,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2614 113),Z6971,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z4084,Z341,Z341⟩,⟨(R u30 Z1319 30),(R Z5150 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2061,Z6052,Z2061,Z2061⟩,⟨Z2853,(R Z7302 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z488,(R (R Z4416 u23 23) u87 87),Z488,Z488⟩,⟨Z1477,(R (R (R Z5327 u23 23) u84 84) u87 87),Z1477,Z1477⟩,⟨(R u107 Z2234 107),Z6422,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7470,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z752,(R Z4787 u84 84),Z752,Z752⟩,⟨(R u128 Z1660 128),(R (R Z5537 u23 23) u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6806,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),Z4859,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1769,(R (R Z5567 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u49 Z2503 49),Z6871,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z180,Z3797,Z180,Z180⟩,⟨(R u30 (R u22 Z1112 22) 30),(R (R Z5083 u78 78) u84 84),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1979,Z5788,Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z7031,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4172 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1361,(R Z5174 u78 78),Z1361,Z1361⟩,⟨Z2090,Z6132,Z2090,Z2090⟩,⟨(R u128 Z2883 128),(R Z7343 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4546,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1529 30),(R Z5371 u84 84),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u107 Z2275 107),Z6484,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3150 109),Z7573,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R (R Z4907 u23 23) u78 78) u87 87),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u107 Z1828 107),Z5598,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2520 113),(R Z6922 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1250 u84 84) u86 86) u87 87),(R Z5115 u78 78),(R (R (R Z1250 u84 84) u86 86) u87 87),(R (R (R Z1250 u84 84) u86 86) u87 87)⟩,⟨Z1996,Z5858,Z1996,Z1996⟩,⟨(R Z2783 u86 86),(R Z7176 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z394,Z4246,Z394,Z394⟩,⟨Z1408,(R Z5206 u84 84),Z1408,Z1408⟩,⟨Z2155,(R Z6272 u16 16),Z2155,Z2155⟩,⟨Z2965,Z7399,Z2965,Z2965⟩⟩,⟨⟨(R Z591 u16 16),Z4616,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1579,(R Z5411 u84 84),Z1579,Z1579⟩,⟨(R u109 Z2317 109),(R Z6715 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),Z7646,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,(R (R Z4969 u23 23) u87 87),Z995,Z995⟩,⟨Z1875,Z5685,Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z6947,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3984,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1302,(R Z5137 u78 78),Z1302,Z1302⟩,⟨Z2048,Z6007,Z2048,Z2048⟩,⟨(R Z2836 u87 87),Z7238,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4382 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1443 124),Z5257,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u43 Z2221 43),Z6340,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2997,Z7429,Z2997,Z2997⟩⟩,⟨⟨(R u109 Z660 109),Z4731,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1617,(R (R Z5522 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u45 Z2334 45),Z6779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7693,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R (R Z1089 u86 86) u87 87),Z5056,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u109 Z1930 109),Z5756,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2650 u60 60),Z6976,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z349 u87 87),Z4116,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1325 30),(R Z5155 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2065,Z6070,Z2065,Z2065⟩,⟨(R Z2864 u64 64),(R Z7307 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z500,Z4426,Z500,Z500⟩,⟨Z1507,(R (R (R Z5331 u23 23) u84 84) u87 87),Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6432,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7484,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z761,(R Z4793 u84 84),Z761,Z761⟩,⟨(R u128 Z1670 128),(R (R Z5542 u23 23) u87 87),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6814,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4864,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R (R Z5573 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6895,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨(R u22 Z1212 22),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1984,Z5792,Z1984,Z1984⟩,⟨Z2748,(R Z7055 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z382,(R Z4186 u78 78),Z382,Z382⟩,⟨Z1367,(R Z5182 u78 78),Z1367,Z1367⟩,⟨Z2095,Z6182,Z2095,Z2095⟩,⟨Z2889,(R Z7358 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z551 107),Z4560,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 (R u22 Z1534 22) 30),(R Z5384 u84 84),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u45 Z2299 45),Z6552,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u30 Z3165 30),Z7593,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u23 23),(R Z4913 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1849,Z5630,Z1849,Z1849⟩,⟨(R u49 Z2524 49),(R Z6927 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1255,(R Z5119 u78 78),Z1255,Z1255⟩,⟨Z2018,Z5956,Z2018,Z2018⟩,⟨Z2787,(R Z7184 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z398,(R (R (R Z4260 u23 23) u84 84) u87 87),Z398,Z398⟩,⟨Z1412,(R (R Z5225 u23 23) u87 87),Z1412,Z1412⟩,⟨Z2177,(R Z6284 u16 16),Z2177,Z2177⟩,⟨(R Z2972 u60 60),Z7407,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z608,Z4644,Z608,Z608⟩,⟨Z1588,(R (R Z5509 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u109 Z2322 109),Z6725,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3246 128),Z7667,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,(R (R Z4978 u23 23) u87 87),Z999,Z999⟩,⟨Z1885,Z5712,Z1885,Z1885⟩,⟨(R u113 Z2557 113),Z6961,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z307,Z4012,Z307,Z307⟩,⟨Z1307,(R Z5141 u78 78),Z1307,Z1307⟩,⟨Z2052,Z6032,Z2052,Z2052⟩,⟨Z2840,Z7275,Z2840,Z2840⟩⟩,⟨⟨Z471,(R (R Z4392 u23 23) u87 87),Z471,Z471⟩,⟨Z1451,Z5269,Z1451,Z1451⟩,⟨(R u43 Z2225 43),Z6384,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z7434,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1624 u87 87),(R (R Z5526 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2339 45),Z6787,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7755,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨(R Z1094 u87 87),(R Z5062 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1955,Z5767,Z1955,Z1955⟩,⟨(R u124 Z2662 124),Z6980,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,(R (R (R Z4134 u23 23) u78 78) u87 87),Z353,Z353⟩,⟨Z1341,(R Z5159 u78 78),Z1341,Z1341⟩,⟨Z2069,Z6080,Z2069,Z2069⟩,⟨(R u128 Z2868 128),(R Z7317 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4466,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1514 u94 94),(R (R (R Z5336 u23 23) u84 84) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2243 43),Z6442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7508,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z774,(R Z4798 u84 84),Z774,Z774⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5546 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,Z6824,Z2435,Z2435⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4878,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R (R Z5579 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z6905,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3830,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u22 Z1216 22),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1988,Z5809,Z1988,Z1988⟩,⟨Z2755,(R Z7062 u16 16),Z2755,Z2755⟩⟩,⟨⟨Z386,Z4208,Z386,Z386⟩,⟨Z1372,(R Z5188 u78 78),Z1372,Z1372⟩,⟨Z2101,(R Z6236 u16 16),Z2101,Z2101⟩,⟨Z2916,(R Z7374 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z558 107),Z4574,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1538 30),(R Z5392 u84 84),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2309 45),Z6638,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3186 128),Z7613,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4919 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1856,Z5652,Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6932,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3882,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1279,(R Z5126 u78 78),Z1279,Z1279⟩,⟨Z2026,Z5976,Z2026,Z2026⟩,⟨Z2801,Z7190,Z2801,Z2801⟩⟩,⟨⟨Z402,(R Z4312 u84 84),Z402,Z402⟩,⟨Z1418,(R (R Z5229 u23 23) u87 87),Z1418,Z1418⟩,⟨Z2203,Z6302,Z2203,Z2203⟩,⟨(R u124 Z2984 124),Z7417,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨Z1601,(R (R Z5513 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z6742,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3293 128),Z7673,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,Z5010,Z1003,Z1003⟩,⟨Z1889,Z5741,Z1889,Z1889⟩,⟨(R u49 Z2579 49),Z6966,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,(R Z4052 u78 78),Z330,Z330⟩,⟨(R u30 Z1313 30),(R Z5146 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2057,Z6042,Z2057,Z2057⟩,⟨Z2846,(R Z7295 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z480,(R (R Z4402 u23 23) u87 87),Z480,Z480⟩,⟨Z1466,Z5288,Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z6410,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7449,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4763 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1636 30),(R (R Z5532 u23 23) u87 87),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2360 109),Z6796,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3317,Z7833,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,⟨(R u22 Z1101 22),(R Z5071 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1965,Z5774,Z1965,Z1965⟩,⟨Z2681,Z7013,Z2681,Z2681⟩⟩,⟨⟨Z359,(R Z4146 u78 78),Z359,Z359⟩,⟨Z1348,(R Z5164 u78 78),Z1348,Z1348⟩,⟨Z2079,Z6088,Z2079,Z2079⟩,⟨(R u128 Z2875 128),(R Z7325 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z511 u78 78),Z4484,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z5348 u84 84),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u43 Z2249 43),Z6464,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3115 45),Z7527,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z809,(R (R Z4816 u23 23) u87 87),Z809,Z809⟩,⟨Z1731,(R (R Z5553 u23 23) u87 87),Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),Z6843,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3403,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z821,(R (R Z4825 u23 23) u87 87),Z821,Z821⟩,⟨Z1755,(R (R Z5561 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z6865,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z174,Z3773,Z174,Z174⟩,⟨(R u22 Z1108 22),(R (R Z5078 u78 78) u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1973,Z5781,Z1973,Z1973⟩,⟨(R u113 Z2718 113),Z7024,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z369,(R Z4162 u78 78),Z369,Z369⟩,⟨(R Z1358 u94 94),(R Z5171 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2087,Z6118,Z2087,Z2087⟩,⟨(R u128 Z2880 128),(R Z7330 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u43 Z528 43),Z4516,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u30 Z1526 30),(R Z5361 u84 84),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u107 Z2272 107),Z6476,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3139 109),Z7570,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z4894,Z907,Z907⟩,⟨(R u107 Z1818 107),Z5587,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),(R Z6919 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1247,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1247,Z1247⟩,⟨Z1993,Z5830,Z1993,Z1993⟩,⟨Z2777,Z7160,Z2777,Z2777⟩⟩,⟨⟨Z391,Z4232,Z391,Z391⟩,⟨Z1391,(R Z5199 u84 84),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6256 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R Z7392 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z587 u16 16),Z4596,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1575,(R Z5404 u84 84),Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z6680,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z7628,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R (R Z4966 u23 23) u87 87),Z992,Z992⟩,⟨Z1864,Z5667,Z1864,Z1864⟩,⟨(R u113 Z2549 113),Z6941,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3926,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1287,(R Z5132 u78 78),Z1287,Z1287⟩,⟨Z2044,Z5992,Z2044,Z2044⟩,⟨Z2821,Z7215,Z2821,Z2821⟩⟩,⟨⟨Z429,(R (R Z4376 u23 23) u87 87),Z429,Z429⟩,⟨(R Z1435 u60 60),Z5236,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2213 43),Z6332,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2989,Z7426,Z2989,Z2989⟩⟩,⟨⟨(R u45 Z634 45),Z4716,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1610,(R (R Z5519 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z6767 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3298 128),Z7682,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,Z5032,Z1008,Z1008⟩,⟨(R u109 Z1918 109),Z5753,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),Z6972,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z344,Z4088,Z344,Z344⟩,⟨(R u30 Z1320 30),(R Z5151 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2062,Z6054,Z2062,Z2062⟩,⟨Z2856,(R Z7303 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z489,(R (R Z4418 u23 23) u87 87),Z489,Z489⟩,⟨Z1503,(R (R (R Z5328 u23 23) u84 84) u87 87),Z1503,Z1503⟩,⟨(R u107 Z2235 107),Z6426,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7475,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z753,(R Z4789 u84 84),Z753,Z753⟩,⟨(R u128 Z1661 128),(R (R Z5538 u23 23) u87 87),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6811,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z827 u78 78),Z4860,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1771,(R (R Z5570 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6872,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3800,Z182,Z182⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (R Z5084 u78 78) u84 84),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1981,Z5789,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z7032,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4176 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,(R Z5178 u78 78),Z1362,Z1362⟩,⟨Z2091,Z6140,Z2091,Z2091⟩,⟨(R u128 Z2884 128),(R Z7349 u16 16),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4548,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 (R u22 Z1530 22) 30),(R Z5377 u84 84),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6486,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3151 109),Z7574,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),(R Z4909 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1833,Z5603,Z1833,Z1833⟩,⟨(R u113 Z2521 113),(R Z6924 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1251 u86 86) u87 87),(R Z5116 u78 78),(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨Z2006,Z5864,Z2006,Z2006⟩,⟨(R Z2784 u86 86),(R Z7177 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z395,Z4248,Z395,Z395⟩,⟨Z1409,(R (R Z5222 u23 23) u87 87),Z1409,Z1409⟩,⟨Z2169,(R Z6276 u16 16),Z2169,Z2169⟩,⟨(R Z2968 u60 60),Z7401,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z602,Z4620,Z602,Z602⟩,⟨Z1582,(R Z5413 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2319 109),Z6716,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3236 u64 64),Z7647,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z996,(R (R Z4973 u23 23) u87 87),Z996,Z996⟩,⟨Z1879,Z5700,Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z6949,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z3996 u23 23) u87 87),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1304,(R Z5138 u78 78),Z1304,Z1304⟩,⟨Z2049,Z6008,Z2049,Z2049⟩,⟨(R Z2837 u87 87),Z7246,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4384 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1445,Z5258,Z1445,Z1445⟩,⟨(R u43 Z2222 43),Z6350,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,Z7430,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z663 109),Z4732,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1621,(R (R Z5523 u23 23) u87 87),Z1621,Z1621⟩,⟨(R u45 Z2335 45),Z6780,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7695,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨Z152,Z3735,Z152,Z152⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z5057 u78 78) u84 84),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u109 Z1931 109),Z5757,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2651,Z6977,Z2651,Z2651⟩⟩,⟨⟨(R Z350 u87 87),Z4120,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1326 30),(R Z5156 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2066,Z6072,Z2066,Z2066⟩,⟨(R Z2865 u64 64),(R Z7310 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z501,Z4432,Z501,Z501⟩,⟨Z1509,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6434,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7502,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z764,(R Z4794 u84 84),Z764,Z764⟩,⟨(R u128 Z1671 128),(R (R Z5543 u23 23) u87 87),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6819,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4870,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,(R (R Z5575 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2509 113),Z6898,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3826,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u22 Z1213 22),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1985,Z5797,Z1985,Z1985⟩,⟨(R u22 Z2749 22),(R Z7056 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z383,(R Z4188 u78 78),Z383,Z383⟩,⟨Z1368,(R Z5183 u78 78),Z1368,Z1368⟩,⟨Z2096,Z6186,Z2096,Z2096⟩,⟨Z2893,(R Z7360 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z554 107),Z4562,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1535 30),(R Z5385 u84 84),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2300 45),Z6560,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u30 Z3176 30),Z7608,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R Z4914 u78 78),Z960,Z960⟩,⟨Z1850,Z5642,Z1850,Z1850⟩,⟨(R u49 Z2525 49),(R Z6928 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3878,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1275,(R Z5120 u78 78),Z1275,Z1275⟩,⟨Z2020,Z5960,Z2020,Z2020⟩,⟨Z2789,(R Z7185 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z399,(R Z4268 u84 84),Z399,Z399⟩,⟨Z1413,(R (R Z5226 u23 23) u87 87),Z1413,Z1413⟩,⟨Z2178,Z6296,Z2178,Z2178⟩,⟨(R u124 Z2973 124),Z7411,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z612,Z4648,Z612,Z612⟩,⟨Z1591,(R (R Z5510 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u109 Z2323 109),Z6727,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z7668,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1000,Z4995,Z1000,Z1000⟩,⟨Z1886,Z5715,Z1886,Z1886⟩,⟨(R u113 Z2558 113),Z6963,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z4032,Z309,Z309⟩,⟨(R u30 Z1308 30),(R Z5142 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2053,Z6034,Z2053,Z2053⟩,⟨Z2841,Z7280,Z2841,Z2841⟩⟩,⟨⟨Z472,(R (R Z4394 u23 23) u87 87),Z472,Z472⟩,⟨(R u124 Z1452 124),Z5271,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u107 Z2226 107),Z6402,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7442,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z724,(R Z4758 u78 78),Z724,Z724⟩,⟨Z1625,(R (R Z5528 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u109 Z2356 109),Z6788,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z7759,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨(R u22 Z1096 22),(R Z5065 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1956,Z5768,Z1956,Z1956⟩,⟨(R u124 Z2665 124),Z6996,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z354,(R (R (R Z4136 u23 23) u78 78) u87 87),Z354,Z354⟩,⟨Z1342,(R Z5160 u78 78),Z1342,Z1342⟩,⟨Z2076,Z6082,Z2076,Z2076⟩,⟨Z2870,(R Z7320 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z508 u78 78),Z4468,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1515 u94 94),(R (R (R Z5338 u23 23) u84 84) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2244 43),Z6450,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3102 124),Z7512,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z775,(R (R Z4813 u23 23) u87 87),Z775,Z775⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5547 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),Z6825,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4879,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R (R Z5580 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z6911,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1217 22),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z1989,Z5818,Z1989,Z1989⟩,⟨Z2763,(R Z7066 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z387,Z4212,Z387,Z387⟩,⟨Z1378,(R Z5189 u78 78),Z1378,Z1378⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z7379 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z559,Z4576,Z559,Z559⟩,⟨(R u30 (R u22 Z1539 22) 30),(R Z5393 u84 84),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u45 Z2310 45),Z6646,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3195 128),Z7614,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u84 84),(R Z4920 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1858,Z5653,Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6933,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z269,Z3883,Z269,Z269⟩,⟨Z1281,(R Z5127 u78 78),Z1281,Z1281⟩,⟨Z2028,Z5978,Z2028,Z2028⟩,⟨Z2804,Z7191,Z2804,Z2804⟩⟩,⟨⟨Z403,(R (R Z4369 u23 23) u87 87),Z403,Z403⟩,⟨Z1419,(R (R Z5230 u23 23) u87 87),Z1419,Z1419⟩,⟨Z2204,Z6304,Z2204,Z2204⟩,⟨(R u124 Z2985 124),Z7418,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z616,Z4692,Z616,Z616⟩,⟨Z1602,(R (R Z5514 u23 23) u87 87),Z1602,Z1602⟩,⟨(R u109 Z2327 109),(R Z6748 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3294 128),Z7674,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,Z5013,Z1004,Z1004⟩,⟨Z1890,Z5743,Z1890,Z1890⟩,⟨(R u49 Z2588 49),Z6967,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z4056,Z331,Z331⟩,⟨(R u30 Z1314 30),(R Z5147 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2058,Z6044,Z2058,Z2058⟩,⟨Z2847,(R Z7296 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z483,(R (R Z4404 u23 23) u87 87),Z483,Z483⟩,⟨(R u30 Z1467 30),Z5290,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2230 107),Z6412,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),Z7451,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4764 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5533 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),Z6800,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3318,Z7834,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z165,Z3764,Z165,Z165⟩,⟨(R u30 (R u22 Z1103 22) 30),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1966,Z5775,Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z7016,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,(R Z4148 u78 78),Z360,Z360⟩,⟨Z1353,(R Z5166 u78 78),Z1353,Z1353⟩,⟨Z2082,Z6092,Z2082,Z2082⟩,⟨Z2876,(R Z7326 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨(R u30 Z1522 30),(R Z5355 u84 84),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2251 43),Z6466,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3117 45),Z7528,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z811,(R (R Z4818 u23 23) u87 87),Z811,Z811⟩,⟨Z1742,(R (R Z5554 u23 23) u87 87),Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),Z6844,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z824 u78 78),Z4827,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1756,(R (R Z5565 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6869,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z176,Z3793,Z176,Z176⟩,⟨(R u30 (R u22 Z1109 22) 30),(R (R Z5079 u78 78) u84 84),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1975,Z5782,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z7025,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,(R Z4166 u78 78),Z372,Z372⟩,⟨(R Z1359 u94 94),(R Z5172 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2088,Z6122,Z2088,Z2088⟩,⟨(R u128 Z2881 128),(R Z7337 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4524,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z5363 u84 84),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u107 Z2273 107),Z6478,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3141 109),Z7571,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨(R (R Z930 u84 84) u86 86),Z4896,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u107 Z1819 107),Z5591,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R Z6920 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1248 u84 84) u86 86) u87 87),(R (R (R Z5113 u23 23) u78 78) u87 87),(R (R (R Z1248 u84 84) u86 86) u87 87),(R (R (R Z1248 u84 84) u86 86) u87 87)⟩,⟨Z1994,Z5838,Z1994,Z1994⟩,⟨Z2781,(R Z7173 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z392,Z4236,Z392,Z392⟩,⟨Z1397,(R Z5203 u84 84),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6261 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2952,(R Z7393 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z588 u16 16),Z4600,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1576,(R Z5408 u84 84),Z1576,Z1576⟩,⟨(R u109 Z2315 109),Z6694,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3232 u64 64),Z7633,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R (R Z4967 u23 23) u87 87),Z993,Z993⟩,⟨Z1873,Z5670,Z1873,Z1873⟩,⟨(R u113 Z2551 113),Z6942,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3934,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1292,(R Z5133 u78 78),Z1292,Z1292⟩,⟨Z2046,Z6005,Z2046,Z2046⟩,⟨Z2834,Z7223,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4378 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,Z5247,Z1440,Z1440⟩,⟨(R u43 Z2214 43),Z6334,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2991,Z7427,Z2991,Z2991⟩⟩,⟨⟨(R u109 Z657 109),Z4720,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1611,(R (R Z5520 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u45 Z2332 45),(R Z6773 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3299 128),Z7683,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,Z5034,Z1009,Z1009⟩,⟨(R u109 Z1924 109),Z5754,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,Z6974,Z2628,Z2628⟩⟩,⟨⟨(R Z347 u87 87),Z4092,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1321,(R Z5152 u78 78),Z1321,Z1321⟩,⟨Z2063,Z6056,Z2063,Z2063⟩,⟨Z2859,(R Z7304 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z495,(R (R Z4420 u23 23) u87 87),Z495,Z495⟩,⟨Z1505,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1505,Z1505⟩,⟨(R u107 Z2236 107),Z6428,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7479,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z755,(R Z4790 u84 84),Z755,Z755⟩,⟨Z1668,(R (R Z5540 u23 23) u87 87),Z1668,Z1668⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6812,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z829 u78 78),Z4861,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1772,(R (R Z5571 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z6885 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z185,Z3811,Z185,Z185⟩,⟨(R u30 (R u22 Z1115 22) 30),(R (R Z5086 u78 78) u84 84),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1982,Z5790,Z1982,Z1982⟩,⟨Z2731,(R Z7037 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z380,(R Z4182 u78 78),Z380,Z380⟩,⟨Z1364,(R Z5179 u78 78),Z1364,Z1364⟩,⟨Z2093,Z6152,Z2093,Z2093⟩,⟨Z2885,(R Z7351 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z547 107),Z4554,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1531 30),(R Z5378 u84 84),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2277 107),Z6540,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3153,Z7575,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z934 u86 86),(R Z4910 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1837,Z5607,Z1837,Z1837⟩,⟨Z2522,(R Z6925 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1252 u84 84) u87 87),(R Z5117 u78 78),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2008,Z5865,Z2008,Z2008⟩,⟨(R Z2785 u86 86),(R Z7178 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z396,Z4252,Z396,Z396⟩,⟨Z1410,(R (R Z5223 u23 23) u87 87),Z1410,Z1410⟩,⟨Z2175,(R Z6278 u16 16),Z2175,Z2175⟩,⟨(R Z2970 u60 60),Z7405,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z603,Z4624,Z603,Z603⟩,⟨Z1584,(R Z5414 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2320 109),Z6718,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z7648,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R (R Z4975 u23 23) u87 87),Z997,Z997⟩,⟨Z1882,Z5710,Z1882,Z1882⟩,⟨(R u113 Z2555 113),Z6954,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z4004,Z300,Z300⟩,⟨Z1305,(R Z5139 u78 78),Z1305,Z1305⟩,⟨Z2050,Z6012,Z2050,Z2050⟩,⟨(R Z2838 u87 87),Z7255,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z459,(R (R Z4386 u23 23) u87 87),Z459,Z459⟩,⟨(R u124 Z1446 124),Z5266,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2223 43),Z6356,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3011 43),Z7431,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4737 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1622 u87 87),(R (R Z5524 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2336 45),Z6781,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3305 128),Z7744,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1939,Z5763,Z1939,Z1939⟩,⟨(R Z2652 u60 60),Z6978,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4124 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1335,(R Z5157 u78 78),Z1335,Z1335⟩,⟨Z2067,Z6074,Z2067,Z2067⟩,⟨(R Z2866 u64 64),(R Z7315 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z505,Z4434,Z505,Z505⟩,⟨Z1510,(R (R (R Z5334 u23 23) u84 84) u87 87),Z1510,Z1510⟩,⟨(R u107 Z2240 107),Z6436,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7506,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z772,(R Z4795 u84 84),Z772,Z772⟩,⟨(R Z1672 u94 94),(R (R Z5544 u23 23) u87 87),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6822,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4874,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,(R (R Z5576 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u113 Z2510 113),(R Z6901 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3828,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u22 Z1214 22),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1986,Z5798,Z1986,Z1986⟩,⟨(R u22 Z2750 22),(R Z7058 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z384,(R (R Z4200 u23 23) u87 87),Z384,Z384⟩,⟨Z1369,(R Z5185 u78 78),Z1369,Z1369⟩,⟨Z2099,Z6218,Z2099,Z2099⟩,⟨(R u49 Z2898 49),(R Z7371 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4568,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 (R u22 Z1536 22) 30),(R Z5386 u84 84),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u45 Z2301 45),Z6616,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3179 u64 64),Z7609,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4915 u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1851,Z5645,Z1851,Z1851⟩,⟨(R u49 Z2526 49),(R Z6929 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3880,Z262,Z262⟩,⟨Z1276,(R Z5122 u78 78),Z1276,Z1276⟩,⟨Z2021,(R Z5968 u16 16),Z2021,Z2021⟩,⟨Z2792,(R Z7186 u16 16),Z2792,Z2792⟩⟩,⟨⟨Z400,(R Z4292 u84 84),Z400,Z400⟩,⟨Z1415,(R (R Z5227 u23 23) u87 87),Z1415,Z1415⟩,⟨Z2201,Z6298,Z2201,Z2201⟩,⟨(R u124 Z2976 124),Z7413,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z613,Z4676,Z613,Z613⟩,⟨(R Z1593 u23 23),(R (R Z5511 u23 23) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2324 109),(R Z6732 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7669,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,Z5000,Z1001,Z1001⟩,⟨Z1887,Z5716,Z1887,Z1887⟩,⟨Z2575,Z6964,Z2575,Z2575⟩⟩,⟨⟨(R Z323 u23 23),Z4036,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1309,(R Z5143 u78 78),Z1309,Z1309⟩,⟨Z2054,(R Z6038 u16 16),Z2054,Z2054⟩,⟨Z2843,(R Z7293 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z475,(R (R Z4396 u23 23) u87 87),Z475,Z475⟩,⟨(R u124 Z1455 124),Z5275,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u107 Z2227 107),Z6404,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7447,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z741,(R Z4759 u78 78),Z741,Z741⟩,⟨(R u30 Z1626 30),(R (R Z5530 u23 23) u87 87),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2357 109),Z6789,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7799,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨Z162,Z3761,Z162,Z162⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z5067 u78 78),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1962,Z5769,Z1962,Z1962⟩,⟨(R u124 Z2671 124),Z6997,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z356,(R Z4142 u78 78),Z356,Z356⟩,⟨Z1343,(R Z5161 u78 78),Z1343,Z1343⟩,⟨Z2077,Z6084,Z2077,Z2077⟩,⟨(R u128 Z2871 128),(R Z7321 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z509,Z4476,Z509,Z509⟩,⟨(R Z1516 u94 94),(R (R (R Z5339 u23 23) u84 84) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2246 43),Z6454,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,Z7525,Z3105,Z3105⟩⟩,⟨⟨Z776,(R (R Z4814 u23 23) u87 87),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5549 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),Z6833,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4881,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R (R Z5582 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z6913,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3837,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1219,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1219,Z1219⟩,⟨Z1990,Z5819,Z1990,Z1990⟩,⟨Z2768,Z7112,Z2768,Z2768⟩⟩,⟨⟨Z388,Z4216,Z388,Z388⟩,⟨Z1383,(R Z5192 u78 78),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7384 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,Z4584,Z565,Z565⟩,⟨(R u30 Z1542 30),(R Z5395 u84 84),(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u45 Z2311 45),Z6660,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3196 128),Z7618,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u87 87),(R Z4943 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,Z5661,Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6934,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,Z3884,Z277,Z277⟩,⟨Z1283,(R Z5128 u78 78),Z1283,Z1283⟩,⟨Z2029,Z5980,Z2029,Z2029⟩,⟨(R Z2813 u23 23),Z7192,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z404,(R (R Z4370 u23 23) u87 87),Z404,Z404⟩,⟨Z1421,(R (R Z5231 u23 23) u87 87),Z1421,Z1421⟩,⟨Z2205,Z6312,Z2205,Z2205⟩,⟨(R u124 Z2986 124),Z7419,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z617,Z4696,Z617,Z617⟩,⟨Z1604,(R (R Z5515 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z6758,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7675,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,Z5015,Z1005,Z1005⟩,⟨(R u45 Z1892 45),Z5745,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),Z6968,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z333,(R (R Z4068 u23 23) u87 87),Z333,Z333⟩,⟨Z1317,(R Z5148 u78 78),Z1317,Z1317⟩,⟨Z2059,Z6048,Z2059,Z2059⟩,⟨Z2850,(R Z7297 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z484,(R (R Z4408 u23 23) u87 87),Z484,Z484⟩,⟨(R u30 Z1468 30),Z5308,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2232 107),Z6418,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),Z7464,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4768 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u128 Z1658 128),(R (R Z5535 u23 23) u87 87),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2363 109),Z6801,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,Z7837,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z166,Z3765,Z166,Z166⟩,⟨(R u30 (R u22 Z1104 22) 30),(R (R Z5075 u78 78) u84 84),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1967,Z5777,Z1967,Z1967⟩,⟨(R u113 Z2712 113),Z7018,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z363,(R Z4152 u78 78),Z363,Z363⟩,⟨(R Z1354 u94 94),(R Z5167 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2084,Z6094,Z2084,Z2084⟩,⟨(R u128 Z2877 128),(R Z7327 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4496,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1523 30),(R Z5356 u84 84),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2269 107),Z6470,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3121 45),Z7552,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z812,(R (R Z4820 u23 23) u87 87),Z812,Z812⟩,⟨Z1745,(R (R Z5558 u23 23) u87 87),Z1745,Z1745⟩,⟨(R u128 Z2475 128),Z6857,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25237 ok25237)
