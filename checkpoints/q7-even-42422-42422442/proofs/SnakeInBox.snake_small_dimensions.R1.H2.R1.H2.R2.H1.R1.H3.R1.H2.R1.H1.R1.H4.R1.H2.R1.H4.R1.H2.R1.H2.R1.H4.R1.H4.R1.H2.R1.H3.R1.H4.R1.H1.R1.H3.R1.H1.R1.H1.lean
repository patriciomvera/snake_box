import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s36083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 8560118003799113007142) (lf 57349)) (node (lf 57728185999397) (lf 954870336271843392) (lf 57728185999397) (lf 57728185999397)) (node (lf 6912860231) (lf 7379517371482252951582) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 9371864829330008408128) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 3195205) (lf 140751448047696) (lf 110512261111941)) (node (lf 61026049810447) (lf 756683910557270032) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472298815690) (lf 8855301938875533361192) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726059) (lf 14161477688) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 3391869) (lf 114908697059465) (lf 114908697059465)) (node (lf 1405158271937216536) (lf 9371954874934276915216) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 8855446076609906966728) (lf 123156980039726) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926084202601) (lf 7674692286165279014920) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 999903581552459926) (lf 107213659013160) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691372719) (lf 1080966172666970136) (lf 106115691372719) (lf 106115691372719)) (node (lf 680011) (lf 131955086458956) (lf 680011) (lf 680011)) (node (lf 1153056760913395896) (lf 130851414065166) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 114360618450986) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 1080976073842098252) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 8855301933377975222302) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 7600977402648716738632) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217674763) (lf 3440975) (lf 9445669815625443835960) (lf 42334217674763)) (node (lf 131403384938639) (lf 7084333429808762830864) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 8855220876281263800364) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873069) (lf 1062965522885083192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1243039678253408260) (lf 878296495001272336) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 103916399583387) (lf 86869740339224) (lf 103916399583387) (lf 103916399583387)) (node (lf 102762974726248130400632852) (lf 9371810776238875213870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 1071934784021839884) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 319523) (lf 1080958479508570156) (lf 319523) (lf 319523)) (node (lf 9371810785588751548590) (lf 1080976068271767576) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 2056395) (lf 7084387493895012302902) (lf 2056395) (lf 2056395)) (node (lf 70926889492541) (lf 129752305074196) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 8560226092389193351210) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 756683904919994384) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7969930299079227113608) (lf 9372026940224896368670) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 9371954907919625748556) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 3408225) (lf 8560226103384309628990) (lf 87420906365067)) (node (lf 8929061901273685835922) (lf 139647641436176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 8264961094718503436332) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 90169080578056) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 31337759285257) (lf 100066497314840) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311917) (lf 1080958476085461016) (lf 68723839311917) (lf 68723839311917)) (node (lf 974871) (lf 112162400469046) (lf 974871) (lf 974871)) (node (lf 68727329415253) (lf 12751192076) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8412490009117514285188) (lf 12886237248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 9371702681051725103134) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810637) (lf 8855446061760190873654) (lf 1810637) (lf 1810637)) (node (lf 141304358985919) (lf 103365099356196) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 129754989428796) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 86871082516496) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 139649252048936) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 9372026969911710318676) (lf 16175145189) (lf 16175145189))) (node (node (lf 7600770206283894702214) (lf 3162479) (lf 9445804952201567518828) (lf 7600770206283894702214)) (node (lf 135802102669479) (lf 8265006115321614434320) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573321) (lf 8265060173910305767468) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485231) (lf 8707628889501600137224) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12550627467) (lf 878301993499017246) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956063) (lf 14227767320) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777753) (lf 109964048269376) (lf 1777753) (lf 1777753)) (node (lf 16577896633) (lf 1153025966801928204) (lf 16577896633) (lf 16577896633))) (node (node (lf 100617059360903) (lf 878307492667850806) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 7822203200455068467230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942040) (lf 927843786141843514) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889525345) (lf 9445588739837034741796) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1138821) (lf 3358983) (lf 7231970444888118886438) (lf 1138821)) (node (lf 101716168335525) (lf 1080971125838446656) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 7084387480700872769566) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 927847084676726848) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 3342661) (lf 130857722298476) (lf 7379454313395251101828)) (node (lf 61027123585039) (lf 6715389541134645952528) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523106831) (lf 8855364989270316662824) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250155) (lf 12617244732) (lf 16846250155) (lf 16846250155))) (node (node (lf 114358941237384) (lf 3506557) (lf 114358941237384) (lf 114358941237384)) (node (lf 105565532897448) (lf 756691601501437976) (lf 105565532897448) (lf 105565532897448)) (node (lf 8855446076609906933904) (lf 6863008546213539004462) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 7674701293364533772296) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080579601) (lf 13087637548) (lf 2080579601) (lf 2080579601)) (node (lf 140200686117039) (lf 918839882200645656) (lf 140200686117039) (lf 140200686117039)) (node (lf 104576584825608356753915930) (lf 131955220676686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 7674701296663068655630) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 9445534699940041080874) (lf 2483101701)) (node (lf 32438747504683) (lf 1008922877850550356) (lf 32438747504683) (lf 32438747504683)) (node (lf 110514274869385) (lf 8855337962174994251806) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 8265069196502723313736) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 8707718990081450033212) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 783705508321542160) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125297806) (lf 109962706092076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057627309) (lf 9126903816) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 878307490117713936) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 837761893560287256) (lf 138001528610987) (lf 138001528610987)) (node (lf 9003002018649834406084) (lf 927837189072076846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011731837160) (lf 855774093314916364) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1368227) (lf 13087653934) (lf 1368227) (lf 1368227)) (node (lf 9371806279240076607646) (lf 116556554731544) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810525) (lf 7379562420672666271798) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 91270471270436) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 129754318340146) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 819734300642705424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8560262142083443753096) (lf 6715398561528040243240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 8265096221399022469198) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431687) (lf 3514795) (lf 9445795919713545322558) (lf 113809185431687)) (node (lf 34638441930791) (lf 7600878292670588829712) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535388905489) (lf 7600896322462261133356) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438094895) (lf 8707601867903835865096) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269787) (lf 109964249595928) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 819750793317302296) (lf 12953559213) (lf 12953559213)) (node (lf 1777863) (lf 131953610063926) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 15972810764) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 30239724216359) (lf 13826023502) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441906360) (lf 6862963501421172195358) (lf 140750441906360) (lf 140750441906360)) (node (lf 778271) (lf 7527136375461634375738) (lf 778271) (lf 778271)) (node (lf 9445881521099734106334) (lf 127554355527716) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 114361960628286) (lf 40134926016521)) (node (lf 103365704237220) (lf 8855148803294062952464) (lf 103365704237220) (lf 103365704237220)) (node (lf 100344827939109294114947140) (lf 7527091329569755938856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 1144037459111149664) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600842271574514024582) (lf 3342703) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9076653869361651925158) (lf 7527172381168909221904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085573265) (lf 9371873825534146887724) (lf 123709085573265) (lf 123709085573265)) (node (lf 131407143362735) (lf 107761266884616) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14765211796) (lf 900827138461597726) (lf 14765211796) (lf 14765211796)) (node (lf 34638576082975) (lf 17046683672) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510288969) (lf 123158187999296) (lf 6510288969) (lf 6510288969)) (node (lf 17248985321) (lf 1153051255569743884) (lf 17248985321) (lf 17248985321))) (node (node (lf 8486322024707362447522) (lf 1080971125167358006) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377215173) (lf 102265185058846) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 9371954898024021098554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249067249) (lf 7010528451209908797478) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 8781695105466144456742) (lf 1138823)) (node (lf 128105521160359) (lf 918844288233209928) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 8264979101420431556638) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 954868682440998976) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3457353) (lf 8707709977384637136946) (lf 1006739467)) (node (lf 105015105904807) (lf 7600833256674315042832) (lf 105015105904807) (lf 105015105904807)) (node (lf 100948774286038799349235726) (lf 1080956277868068904) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792478797) (lf 14161674320) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 819741997224149016) (lf 33539064487979) (lf 33539064487979)) (node (lf 1745107) (lf 7084387489496965791790) (lf 1745107) (lf 1745107)) (node (lf 13577380161132323242064) (lf 8781695088973470040072) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 6509813777) (lf 900827139401121836) (lf 6509813777) (lf 6509813777)) (node (lf 105015911243935) (lf 1144019866924613656) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056413) (lf 14228095060) (lf 2056413) (lf 2056413)) (node (lf 17114816755) (lf 8781587005880947834894) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 9445579735936314867754) (lf 2483200005)) (node (lf 102816082665643) (lf 1080987068958376032) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035269) (lf 918821193724297246) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 9371954905720602493000) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3424599) (lf 8560172059089269456956) (lf 1171471)) (node (lf 32439284424723) (lf 105562780467216) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523156041) (lf 123156845821996) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 6272532570977943535624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546515) (lf 107212048400400) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 783720896249823256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003002017000365523092) (lf 8855446057362144362542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011597586640) (lf 11408850956) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10773096719422698307588) (lf 900827139535339566) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4362575929) (lf 131949717749784) (lf 4362575929) (lf 4362575929)) (node (lf 6241820749) (lf 8265006136212335362102) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 8781397866791225835556) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3440943) (lf 114361557975096) (lf 10134560903)) (node (lf 59926403964965) (lf 927820693310210064) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 9371729708147047514152) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040680) (lf 1008919574550937678) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96217938911371) (lf 3178857) (lf 9445669822222513602628) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 7379535378184181071888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192777) (lf 9371783753541599313964) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 6789149491433807593480) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302683) (lf 131954482479128) (lf 1302683) (lf 1302683)) (node (lf 35738356244527) (lf 1008901980485435416) (lf 35738356244527) (lf 35738356244527)) (node (lf 2023635) (lf 109963645616186) (lf 2023635) (lf 2023635)) (node (lf 2089207) (lf 1071957873766367244) (lf 2089207) (lf 2089207))) (node (node (lf 88859811120685952419553314) (lf 15033983072) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 8264916051025648255006) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 864793391358541882) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 140748495257636) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869319544422404) (lf 3277119) (lf 140750240088126) (lf 79791760605869319544422404)) (node (lf 1062952877763674276) (lf 92368640737296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 819747499480105000) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 1826828) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361898509) (lf 3457393) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 900799098633388048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 1080958476891324460) (lf 114912724066449) (lf 114912724066449)) (node (lf 8855513644349823500462) (lf 130851011411976) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14765490324) (lf 89620801880094) (lf 14765490324) (lf 14765490324)) (node (lf 69823216672815) (lf 1008906378532012056) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564368585) (lf 112163608428616) (lf 14564368585) (lf 14564368585)) (node (lf 16443580601) (lf 7674593210272011567118) (lf 16443580601) (lf 16443580601))) (node (node (lf 1384489) (lf 900827140340645946) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 113260301500446) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 8265042170506912530496) (lf 1876163) (lf 1876163)) (node (lf 141304358904001) (lf 114360350015526) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 101166478721066) (lf 1204363)) (node (lf 128104447385737) (lf 109964250021960) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 7527136360068471586846) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 9371954901322555981888) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3457357) (lf 9445588747533616136242) (lf 13624270987)) (node (lf 131404458746027) (lf 9371720687753653223440) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858300559) (lf 6715398563727063498796) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 15839420524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 927828389891653656) (lf 105016045559979) (lf 105016045559979)) (node (lf 1744981) (lf 7600923345159537033262) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 846754799297871884) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6510092313) (lf 1008900880973791267) (lf 6510092313) (lf 6510092313)) (node (lf 140200551833775) (lf 1008916274136809496) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826971) (lf 139653010145376) (lf 1826971) (lf 1826971)) (node (lf 16846250171) (lf 93468420816916) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 8781505956480817807402) (lf 11074084997)) (node (lf 129205167038635) (lf 131952335093872) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 8855446048566051340318) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 8855365009061525962828) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794827) (lf 3440987) (lf 9445669817824467091516) (lf 43432789794827)) (node (lf 837769598262853778) (lf 116557896908816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750412361) (lf 6863008545114027376684) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7674485120582419595272) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 107213926793240) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 900814488306286616) (lf 1548349) (lf 1548349)) (node (lf 680007) (lf 1144009971320455214) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 1062942977795899404) (lf 16577880243) (lf 16577880243))) (node (node (lf 95119098552453) (lf 107214061666350) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421881) (lf 6862945487022662680606) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305037) (lf 8265060179407863906358) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186097745982) (lf 7010528450110397169700) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 104466221613116) (lf 11208351879)) (node (lf 33538124849165) (lf 1143993478645219344) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772246155) (lf 112161460944936) (lf 15772246155) (lf 15772246155)) (node (lf 16175145191) (lf 8855446078252865290324) (lf 16175145191) (lf 16175145191))) (node (node (lf 113810124955783) (lf 3342697) (lf 8781713142954398154832) (lf 113810124955783)) (node (lf 105015777091751) (lf 8855274904083629555728) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858317001) (lf 8855337969871575646252) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735759) (lf 9445480638052814864392) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671579283) (lf 878296495940796446) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 12885426200) (lf 35738356211743) (lf 35738356211743)) (node (lf 2023623) (lf 123157785346106) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 1062952873400696844) (lf 16577880247) (lf 16577880247))) (node (node (lf 96218610196615) (lf 17046986878) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336097181701) (lf 95668115193886) (lf 42336097181701) (lf 42336097181701)) (node (lf 141302345474257) (lf 8265060181606887161914) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841345) (lf 7231970443788607258660) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 110510650499207) (lf 3440961) (lf 140750642741316) (lf 110510650499207)) (node (lf 25841409253391) (lf 7527028265980833103888) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 9371783751342576058408) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 855774094724415524) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 31339772715033) (lf 8855364976076177129488) (lf 31339772715033) (lf 31339772715033)) (node (lf 132506252353737) (lf 105564793733166) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 8560117987306438590472) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572064459407374) (lf 13087604776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691405495) (lf 900822184887795736) (lf 106115691405495) (lf 106115691405495)) (node (lf 1777865) (lf 139651399532616) (lf 1777865) (lf 1777865)) (node (lf 17248755897) (lf 103363622961166) (lf 17248755897) (lf 17248755897))) (node (node (lf 31338833174537) (lf 107214866972730) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 10604216350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 7600977398250670227520) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 134151559610406) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 90117) (lf 3260675) (lf 8781478932684030279718) (lf 90117)) (node (lf 57727112224777) (lf 1008911880586788928) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302181895) (lf 8264961087021922041886) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 7822347334334842257472) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 3227973) (lf 129757942218856) (lf 110512261177481)) (node (lf 34637770711055) (lf 9371702673355143708688) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464516) (lf 864783495753891880) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846282987) (lf 14966784056) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731948680) (lf 3416479) (lf 9731948680) (lf 9731948680)) (node (lf 12953526455) (lf 1080943083728535568) (lf 12953526455) (lf 12953526455)) (node (lf 8265082710607389065360) (lf 131953073193006) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856913489) (lf 8560136001704948105224) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 999903581552459918) (lf 783720904101576748) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691372703) (lf 102262903357464) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007699) (lf 13691224140) (lf 1007699) (lf 1007699)) (node (lf 1108019664322756792) (lf 134149948997646) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1089541) (lf 3408153) (lf 129753781469226) (lf 1089541)) (node (lf 1044936279962468488) (lf 112163273277516) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135754527527676485861384) (lf 864777998195752990) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 8265060189303468556360) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3457359) (lf 8781713129760258621496) (lf 42334217707533)) (node (lf 131404458745999) (lf 7600842263873569800208) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 100067101294636) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307900154029) (lf 1071972722139840568) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408787) (lf 13087408144) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393259) (lf 1144001175226662936) (lf 138001394393259) (lf 138001394393259)) (node (lf 119311307415701) (lf 8855337970971087274030) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856721) (lf 765702099425329164) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 352291) (lf 1080971124496269356) (lf 352291) (lf 352291)) (node (lf 9371810785588751548574) (lf 112158508154904) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1663131) (lf 8264979114614571089974) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 140747421515796) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 882795696851320965) (lf 3162407) (lf 8781713122063677227050) (lf 882795696851320965)) (node (lf 8633913991695816810658) (lf 774698303697911824) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8560226109437932765320) (lf 1144001175227432990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 1080976069077368908) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 3440993) (lf 8781695118660283990078) (lf 96216999387275)) (node (lf 1499191) (lf 6863008529720864587792) (lf 1499191) (lf 1499191)) (node (lf 62127843434513) (lf 819749698503360556) (lf 62127843434513) (lf 62127843434513)) (node (lf 61030076637231) (lf 6789140484234552836104) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3825410057) (lf 107214597963800) (lf 3825410057) (lf 3825410057)) (node (lf 106115557187757) (lf 94566321848344) (lf 106115557187757) (lf 106115557187757)) (node (lf 103367511432038938879508502) (lf 113261912113206) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329300565) (lf 13959299084) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1026913085091496068) (lf 13087801408) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1153027620231151800) (lf 6420241643651337650206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 794719) (lf 1008906380411404342) (lf 794719) (lf 794719)) (node (lf 141304358887615) (lf 104464611000356) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3178809) (lf 130854501072956) (lf 1122313)) (node (lf 130303739125925) (lf 6715326490739862650896) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 6863008542915004121128) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 1144030862041382996) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7600842263877932630150) (lf 3211631) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015642841255) (lf 8855301925681393827856) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595529) (lf 8855355984270085161004) (lf 132505178595529) (lf 132505178595529)) (node (lf 131407411798191) (lf 101164197019656) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 12684845205) (lf 878304192522305566) (lf 12684845205) (lf 12684845205)) (node (lf 34638576148527) (lf 15033171992) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288981) (lf 112163071557696) (lf 6510288981) (lf 6510288981)) (node (lf 17249001705) (lf 1153029265336860684) (lf 17249001705) (lf 17249001705))) (node (node (lf 127005875364007) (lf 918841538581725238) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 783713204902936606) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 9371873833230728282170) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889525313) (lf 8781695104366632828964) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 8781496947082539794470) (lf 1204357)) (node (lf 92919941079177) (lf 105564056027200) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 7379535385880762466334) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 9371873836529263165504) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812293645844612) (lf 3375433) (lf 140753327095916) (lf 900812293645844612)) (node (lf 11142112669538808283150) (lf 6862963493724590800912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028331806735) (lf 8855446054063609479208) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 14966816828) (lf 15772246187) (lf 15772246187))) (node (node (lf 13959831688) (lf 3539325) (lf 13959831688) (lf 13959831688)) (node (lf 1531963) (lf 774706000279355416) (lf 1531963) (lf 1531963)) (node (lf 8855446076609772716176) (lf 7084369475098456277038) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 70926084186193) (lf 8560145008904202862600) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 4362330137) (lf 819749701120606252) (lf 4362330137) (lf 4362330137)) (node (lf 140200686117023) (lf 927847081589604376) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827037) (lf 13825441870) (lf 1827037) (lf 1827037)) (node (lf 8523849851) (lf 8781505941087655018510) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 7010609518202224869418) (lf 4630585349)) (node (lf 32438747488267) (lf 1080980471888609364) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912455614601) (lf 900806795214782494) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 8855365006862502707272) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270329483274) (lf 3424597) (lf 8781505966376422457404) (lf 9887797121270329483274)) (node (lf 1071961176664260750) (lf 9371729694952907980816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125265038) (lf 112161729380396) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307497500845) (lf 846751500762972168) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080579607) (lf 918841536031588368) (lf 2080579607) (lf 2080579607)) (node (lf 102816351084699) (lf 864783491727163416) (lf 102816351084699) (lf 102816351084699)) (node (lf 8117540287063797563540) (lf 8265096203806836424750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 1062939679260966924) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1400995) (lf 878301994572759086) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1080987063388209176) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 7527136373262611120182) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 6789149506826970382372) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617368583) (lf 3457321) (lf 103366441533496) (lf 2617368583)) (node (lf 1417261) (lf 864770297587499024) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 6862972514117985091624) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8855392031758801862734) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3539297) (lf 9445804926912800079934) (lf 96217938927759)) (node (lf 34638307680295) (lf 8264961079325340647440) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192781) (lf 8264979109117012951084) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 8781388844198808289288) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3959676955) (lf 112163272884248) (lf 3959676955) (lf 3959676955)) (node (lf 105565801365676) (lf 837765192095219736) (lf 105565801365676) (lf 105565801365676)) (node (lf 2023641) (lf 12214829110) (lf 2023641) (lf 2023641)) (node (lf 7986896951) (lf 16375513100) (lf 7986896951) (lf 7986896951))) (node (node (lf 30239724199943) (lf 15033172003) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 7379472335485979164702) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 7600923351756606799930) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 129753378816036) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926082057) (lf 3473723) (lf 127556100358206) (lf 40134926082057)) (node (lf 1062952877763674276) (lf 711647914283483152) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 7600878305864728363048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 1144046255204171888) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 7600959357463881646096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178595473) (lf 8265096202707324796972) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773255855) (lf 114358336749576) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120958896783508) (lf 918841536971112478) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216705583) (lf 837769590141796376) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288921) (lf 131954281152576) (lf 6510288921) (lf 6510288921)) (node (lf 17248985305) (lf 90169483231246) (lf 17248985305) (lf 17248985305))) (node (node (lf 8486285992611741450374) (lf 107214598537270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111478853765) (lf 105563719991326) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1080966173472718906) (lf 1892581) (lf 1892581)) (node (lf 17249067233) (lf 101166210285606) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 8781713119864653971494) (lf 1204359)) (node (lf 128104447402121) (lf 927851487487967304) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 837756400431480862) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 9371900858127027437632) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3490121) (lf 9445579740334361378866) (lf 2885787659)) (node (lf 96218744414351) (lf 8264916043329066860560) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 9372026945722454507560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 14966980688) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 864777994168942616) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728707) (lf 8264979110216524578862) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323209296) (lf 8781713103371979554824) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 6510092319) (lf 918828892922937388) (lf 6510092319) (lf 6510092319)) (node (lf 140200551866543) (lf 918844280247222296) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810587) (lf 139652204838996) (lf 1810587) (lf 1810587)) (node (lf 17114816747) (lf 90169885884436) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 7231979454286396899370) (lf 4630683653)) (node (lf 96218878664843) (lf 123156242071648) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455598217) (lf 927828392979054622) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1080973870054113352) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 3490135) (lf 8781532987974186729532) (lf 25840603766799)) (node (lf 63225878470707) (lf 109960827043856) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412365) (lf 131952938975276) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218401956012) (lf 78074452492296) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12282159251) (lf 1144021517400522768) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 11543085080) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 729171) (lf 1008901982364893230) (lf 729171) (lf 729171)) (node (lf 7852679219) (lf 846770192460890124) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274378863047984037892) (lf 918841538044854318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575997) (lf 1144046255204073496) (lf 8657575997) (lf 8657575997)) (node (lf 8389369941) (lf 8855301946572114755638) (lf 8389369941) (lf 8389369941)) (node (lf 70927023726655) (lf 9445480653445977653284) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 127555697705016) (lf 11208302727)) (node (lf 33538124898317) (lf 1008885487810838544) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980235) (lf 100066832859176) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 9371954909019137376334) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955787) (lf 3211625) (lf 8781713136357328388164) (lf 113810124955787)) (node (lf 93696104730989123407757334) (lf 7527109330774125920272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750363153) (lf 7527172396562072010796) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 6936723444023752441864) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269907) (lf 13087244312) (lf 1269907) (lf 1269907)) (node (lf 35738356244511) (lf 95665833492504) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728663) (lf 112162668904506) (lf 1728663) (lf 1728663)) (node (lf 2023655) (lf 855787287454646284) (lf 2023655) (lf 2023655))) (node (node (lf 88859811084653856798556166) (lf 16107462768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 8855211861385427648542) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 9371810782835944980538) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 6936804524210208047140) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79791760605869320014209030) (lf 3350935) (lf 114362363281476) (lf 79791760605869320014209030)) (node (lf 129754989961380) (lf 6715371526736136437776) (lf 129754989961380) (lf 129754989961380)) (node (lf 121510062301381) (lf 9371765736944066543656) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 14966439950) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140973577) (lf 3482023) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 7600977371862391160848) (lf 1515577) (lf 1515577)) (node (lf 132506252353741) (lf 9372026947921477763116) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762365821102) (lf 134149546344456) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302559) (lf 107212987924510) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 100063880069144) (lf 69823216672799) (lf 69823216672799)) (node (lf 1777877) (lf 123158724870216) (lf 1777877) (lf 1777877)) (node (lf 16443449529) (lf 9445480641351349747726) (lf 16443449529) (lf 16443449529))) (node (node (lf 31338833174565) (lf 918841538850160698) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 116558836432926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 8855337980866691924032) (lf 1876131) (lf 1876131)) (node (lf 141304358772929) (lf 127554489745446) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335435) (lf 3293455) (lf 103365502009386) (lf 1335435)) (node (lf 128105521160329) (lf 1144024269602144328) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 7600923336363444011038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 1080969472007602240) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3490125) (lf 8707718987882426777656) (lf 11476885643)) (node (lf 131403384971407) (lf 95667175669776) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858267791) (lf 6862972516317008347180) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630988) (lf 15973736558) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 107212047581200) (lf 1220629) (lf 1220629)) (node (lf 138001528627387) (lf 954849988058529816) (lf 138001528627387) (lf 138001528627387)) (node (lf 64327135043605) (lf 8265006131814288850990) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 855761998686830604) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6510092305) (lf 1008900885470511148) (lf 6510092305) (lf 6510092305)) (node (lf 140200551833759) (lf 109959484866584) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 16107143280) (lf 1728715) (lf 1728715)) (node (lf 1144052310303654074) (lf 6789167512429386874900) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 9002866885365735079978) (lf 13221568645)) (node (lf 129204227498123) (lf 131954482577520) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035209) (lf 1008893186271871006) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 927853681746493516) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794823) (lf 3490139) (lf 9445777904215524180028) (lf 43432789794823)) (node (lf 1089973376620322978) (lf 123154966773776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843434569) (lf 7379517379178834346028) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 6272559592575707807752) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 819742003734659206) (lf 107214061027352) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738222026797) (lf 918828887084204056) (lf 35738222026797) (lf 35738222026797)) (node (lf 974931) (lf 102266795671606) (lf 974931) (lf 974931)) (node (lf 16846315699) (lf 11945787404) (lf 16846315699) (lf 16846315699))) (node (node (lf 125905692598437) (lf 1144021519413788718) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744829) (lf 7084306415907579953182) (lf 141300197744829) (lf 141300197744829)) (node (lf 1843421) (lf 918834387863830582) (lf 1843421) (lf 1843421)) (node (lf 115457138711701987074490430) (lf 8707628904894762926116) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 107764756545596) (lf 13355835527)) (node (lf 59927477723173) (lf 6198817656675055681552) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 116559507521576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404841) (lf 1008922873085821012) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113811198697607) (lf 3178861) (lf 9003074071839315427408) (lf 113811198697607)) (node (lf 105015777091735) (lf 7379562399781945344016) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573325) (lf 900814491796176940) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735727) (lf 93467615510536) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671579275) (lf 878297595452440606) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956087) (lf 13422362648) (lf 69823350956087) (lf 69823350956087)) (node (lf 1630359) (lf 131953878499386) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 936853181466918924) (lf 17114783975) (lf 17114783975))) (node (node (lf 127005338443943) (lf 17047249022) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734143692805) (lf 6715398556030482104350) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345441489) (lf 918836586887086138) (lf 141302345441489) (lf 141302345441489)) (node (lf 70927023743073) (lf 8707709969688055742500) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 110512261111943) (lf 3473729) (lf 127557308317776) (lf 110512261111943)) (node (lf 61026049810471) (lf 7600815242275805528080) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 7379562412976084877352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 14966636582) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3187075) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953443865) (lf 954842294161932304) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709085524113) (lf 109962840309806) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946281) (lf 8707691939896383438856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 105014032031887) (lf 878304193193394216) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691405487) (lf 918836583665713176) (lf 106115691405487) (lf 106115691405487)) (node (lf 761931) (lf 113263388508236) (lf 761931) (lf 761931)) (node (lf 15638143161) (lf 104463134605326) (lf 15638143161) (lf 15638143161))) (node (node (lf 57728185999399) (lf 1144021520219095098) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 139648580960286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 8265060184905422045248) (lf 1990891) (lf 1990891)) (node (lf 141303419248833) (lf 140748629475366) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 9445561719338782097446) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 1008913531800387648) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 819742001921966110) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 8265069192104676802624) (lf 1597603) (lf 1597603))) (node (node (lf 756683911430455428) (lf 3260741) (lf 130857453863016) (lf 756683911430455428)) (node (lf 61027123585063) (lf 6420241635954756255760) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062970472298815684) (lf 9371810772940340330536) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040943819) (lf 12617146428) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358941237384) (lf 3441021) (lf 114358941237384) (lf 114358941237384)) (node (lf 12416639145) (lf 9372026932528314974224) (lf 12416639145) (lf 12416639145)) (node (lf 8855378520966094717072) (lf 11677958190) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 70926084202577) (lf 9445579717244617195528) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 999903581552427150) (lf 878297596391964716) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117047) (lf 1144016568389681176) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 139651667968076) (lf 1007691) (lf 1007691)) (node (lf 1153056760108089528) (lf 140747018862606) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 872488965) (lf 3424537) (lf 140748897910826) (lf 872488965)) (node (lf 1044936279962452104) (lf 1144026468625399884) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614661) (lf 9371810767442782191646) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 8855355999663247949896) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652990688889487364) (lf 3490127) (lf 7231979464182001549372) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 8264925050528321617936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125297862) (lf 102266124582956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823949) (lf 1071972722945146948) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295408773) (lf 878301992559493136) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276715) (lf 11274616856) (lf 105015911276715) (lf 105015911276715)) (node (lf 134705007206597) (lf 7822347324439237607470) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347153) (lf 11006148620) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 417827) (lf 107213927448620) (lf 417827) (lf 417827)) (node (lf 9371810785588751483038) (lf 113258019799064) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2056347) (lf 837769594571014198) (lf 2056347) (lf 2056347)) (node (lf 114852675792889672658419804) (lf 8707691946493453205524) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1105927) (lf 3211559) (lf 9445804915917683802154) (lf 1105927)) (node (lf 8633859947400709554314) (lf 783705503086870544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 94569274638376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 9372026965513663807564) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 3473761) (lf 9445777905315035807806) (lf 87420906365063)) (node (lf 34638441930803) (lf 7084369458605781860368) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750395977) (lf 7379535393577343860780) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 6936714436824497684488) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5973155865) (lf 107214866432024) (lf 5973155865) (lf 5973155865)) (node (lf 12953559227) (lf 1144008871808172056) (lf 12953559227) (lf 12953559227)) (node (lf 1777875) (lf 116560447045686) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 15570108428) (lf 16443662549) (lf 16443662549))) (node (node (lf 1026915284114751620) (lf 13423108168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140750441922748) (lf 94568603549726) (lf 140750441922748) (lf 140750441922748)) (node (lf 778319) (lf 9371954895824997842998) (lf 778319) (lf 778319)) (node (lf 140204578824383) (lf 107763145932836) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 22541666230281) (lf 3277113) (lf 134153036005436) (lf 22541666230281)) (node (lf 130304812884139) (lf 7084261372214724771856) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162573) (lf 7084369471799921393704) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 1080987064193646688) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7600842271574581174410) (lf 3260783) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015642742935) (lf 864770301614358544) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858284177) (lf 8265069181109560524844) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773452495) (lf 103363220307976) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14832607381) (lf 864780749256523806) (lf 14832607381) (lf 14832607381)) (node (lf 34638576148511) (lf 16107044888) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973385289) (lf 113262583201856) (lf 5973385289) (lf 5973385289)) (node (lf 17249001657) (lf 1071971067906097164) (lf 17249001657) (lf 17249001657))) (node (node (lf 127005338427527) (lf 1008913531129298998) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 9371729702649489375262) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909264) (lf 8855446063959214129210) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70926889394241) (lf 93469628776486) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 8707718977986822127654) (lf 1335429)) (node (lf 128104447402149) (lf 107215269625920) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 7527109338470707314718) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 8265096213702441074752) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812294115631238) (lf 3408201) (lf 140753461313646) (lf 900812294115631238)) (node (lf 11142328850567594852366) (lf 7379472327789397770256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 43435743043599) (lf 1008898683830009896) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 14161526846) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 34638710399027) (lf 783713199668314136) (lf 34638710399027) (lf 34638710399027)) (node (lf 696403) (lf 8264961095818015064110) (lf 696403) (lf 696403)) (node (lf 70926084153425) (lf 8781505937789120135176) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6509813785) (lf 878301994438541356) (lf 6509813785) (lf 6509813785)) (node (lf 105015911309471) (lf 954868679756480536) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 139651802185806) (lf 1810643) (lf 1810643)) (node (lf 8389615675) (lf 8560226076996030562318) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 8707709972986590625834) (lf 2483134469)) (node (lf 58827831894059) (lf 1144030866671910996) (lf 58827831894059) (lf 58827831894059)) (node (lf 128106595147913) (lf 9371846796239801221150) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 8855446071655795523656) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270128132100) (lf 3473749) (lf 9445588753031174275132) (lf 9887797121270128132100)) (node (lf 1071961176664227982) (lf 100065222246416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 113261241024556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 855758700151930888) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691192343) (lf 1008913528579162128) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 1008898681950502936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9003002018649834406036) (lf 8855392014166615818286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731837136) (lf 11140382732) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1466531) (lf 878304193596047406) (lf 1466531) (lf 1466531)) (node (lf 4362592317) (lf 123153624596504) (lf 4362592317) (lf 4362592317)) (node (lf 6510321741) (lf 7600923349557583544374) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 6936723459416915230756) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 79187223900077411688054791) (lf 3195179) (lf 104465953177656) (lf 79187223900077411688054791)) (node (lf 33538124898341) (lf 900799095143333904) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 8264925063722461151272) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 9371900865823608832078) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 3162467) (lf 8707800059272789360708) (lf 113810124972175)) (node (lf 93694038668630720082395158) (lf 819734305340571664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395921) (lf 8855274919476792344620) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735787) (lf 9445471630853560107016) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3959644179) (lf 113262784528408) (lf 3959644179) (lf 3959644179)) (node (lf 1564735) (lf 864786790262095896) (lf 1564735) (lf 1564735)) (node (lf 1777815) (lf 139650191573046) (lf 1777815) (lf 1777815)) (node (lf 8523800631) (lf 17180917772) (lf 8523800631) (lf 8523800631))) (node (node (lf 56628540203047) (lf 15033720928) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 7527046288075924013086) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 8265006138411358617658) (lf 1827023) (lf 1827023)) (node (lf 9445881521099197104318) (lf 130852890460196) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79790579942186610048679940) (lf 3506491) (lf 129755123646526) (lf 79790579942186610048679940)) (node (lf 129753983303844) (lf 9371657637358869921808) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724082885) (lf 7822239234749645635624) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145129) (lf 14966390792) (lf 16175145129) (lf 16175145129))) (node (node (lf 9346855575561) (lf 3408241) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 8265042144118633463824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 8855446056262632734764) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 127552476479496) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14765490330) (lf 1008913529518686238) (lf 14765490330) (lf 14765490330)) (node (lf 69823216705567) (lf 864791188308672536) (lf 69823216705567) (lf 69823216705567)) (node (lf 5973286937) (lf 12885917760) (lf 5973286937) (lf 5973286937)) (node (lf 17248985273) (lf 7674584203072756809742) (lf 17248985273) (lf 17248985273))) (node (node (lf 8486322021408760414342) (lf 1144021519950659638) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907571875973) (lf 109961766567966) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 1144016568390221882) (lf 1925349) (lf 1925349)) (node (lf 17249067201) (lf 103365233573926) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 9445795906519405789222) (lf 1335431)) (node (lf 101716168319113) (lf 1008916280780783688) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 9371783745845017919518) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 8855446067257749012544) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403045515) (lf 3375437) (lf 7674701316454277955634) (lf 10403045515)) (node (lf 131403384971431) (lf 8855211853688846254096) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929432590) (lf 1144006672785571880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 15571083368) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 900806791724777496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990867) (lf 837765196524503086) (lf 1990867) (lf 1990867)) (node (lf 13577380161132188991568) (lf 765690004797243404) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 4362280977) (lf 918841537910636588) (lf 4362280977) (lf 4362280977)) (node (lf 140200551866527) (lf 927851479636181016) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827019) (lf 131956428636256) (lf 1827019) (lf 1827019)) (node (lf 17114816699) (lf 91269397528596) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 7674701312056231444522) (lf 4630814725)) (node (lf 129204361732267) (lf 123158389555296) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107668906181) (lf 8265096195010743402526) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1144024264971616328) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789811215) (lf 3359067) (lf 9445615774628938547260) (lf 43432789811215)) (node (lf 133603213631667) (lf 112159850332176) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 11543740460) (lf 62127843434573) (lf 62127843434573)) (node (lf 1067481769849749676) (lf 6936615357632695353352) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546503) (lf 107212987154456) (lf 10671546503) (lf 10671546503)) (node (lf 9224218816401005428890) (lf 819749693805658136) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 729159) (lf 9371954891426951331886) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 855777391849848844) (lf 16846332147) (lf 16846332147))) (node (node (lf 10773348921001831055364) (lf 1008913530592428078) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8657575993) (lf 139646433460248) (lf 8657575993) (lf 8657575993)) (node (lf 8389369933) (lf 864791192335286326) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634747998) (lf 93469494558756) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 129754720993336) (lf 13355786375)) (node (lf 59927477723179) (lf 1080943082922508304) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772278987) (lf 102265856147496) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960348811304) (lf 1080977168588996686) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113811198697611) (lf 3228009) (lf 9445795923012080205892) (lf 113811198697611)) (node (lf 101717107957927) (lf 7600896307069098344464) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843385361) (lf 7600959372857044434988) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058063) (lf 8560036922513145774088) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269899) (lf 139651063988248) (lf 1269899) (lf 1269899)) (node (lf 69823350956091) (lf 12214255640) (lf 69823350956091) (lf 69823350956091)) (node (lf 2023647) (lf 113262180548666) (lf 2023647) (lf 2023647)) (node (lf 2023607) (lf 882808885621522444) (lf 2023607) (lf 2023607))) (node (node (lf 88859811120682653817520134) (lf 1335420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 774706005648179230) (lf 46734412161093) (lf 46734412161093)) (node (lf 8657838161) (lf 8265042167208377647162) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841393) (lf 8560118002699601379364) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 79791760605869320014209028) (lf 3375425) (lf 127556503011396) (lf 79791760605869320014209028)) (node (lf 1433647) (lf 6862945479326081286160) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 7084387486198430908456) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 14161313828) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 3506545) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558569) (lf 8855355968876922372112) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709085556881) (lf 100067235512366) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762097385646) (lf 140746616209416) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080563215) (lf 1144021518340046878) (lf 2080563215) (lf 2080563215)) (node (lf 69823216607263) (lf 1144014369366392856) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101272265) (lf 131954818023496) (lf 15101272265) (lf 15101272265)) (node (lf 17248887001) (lf 7010528438015769264142) (lf 17248887001) (lf 17248887001))) (node (node (lf 22542605918217) (lf 1008913531397734458) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 123155906297886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 900825486912454720) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 129753513033766) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597579) (lf 3424531) (lf 104465013653546) (lf 1597579)) (node (lf 828755251310133384) (lf 927853686511222860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135164195684672269221896) (lf 7822284265248361283614) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 9372026958916594040896) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3359055) (lf 8781505964177399201848) (lf 13624500363)) (node (lf 105015105872015) (lf 6715398548333900709904) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967695) (lf 7379481350381815316524) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630956) (lf 17181696128) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 46730922074117) (lf 878288798419763216) (lf 46730922074117) (lf 46730922074117)) (node (lf 103916399648939) (lf 1008893184392282136) (lf 103916399648939) (lf 103916399648939)) (node (lf 102762974726248130400632900) (lf 8855301942174068244526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 936826793187459084) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1297089473536049168) (lf 1008900880973979692) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 140200551768223) (lf 1144024264971190296) (lf 140200551768223) (lf 140200551768223)) (node (lf 2056403) (lf 139654083887216) (lf 2056403) (lf 2056403)) (node (lf 70926889558125) (lf 7010528441314304147476) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 9445588743135569625130) (lf 11074183301)) (node (lf 102816082649227) (lf 1144046259834699888) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107668906121) (lf 9371954882630858309662) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 8855446073854818779212) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3318163) (lf 7674728344649111994430) (lf 43433863667727)) (node (lf 1089971177395601554) (lf 131951059927056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523123217) (lf 7527091331768779194412) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574767) (lf 8707529810309797806088) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677893641) (lf 1335320) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311931) (lf 927836086473162776) (lf 68723839311931) (lf 68723839311931)) (node (lf 974919) (lf 105565330604086) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 12348489740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774711505958748292) (lf 12215148598) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 141300197744825) (lf 8264898036627138740254) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 927841587118587958) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 97867541135396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3473719) (lf 114361826410556) (lf 11208417415)) (node (lf 59926403915789) (lf 6346391609265000529936) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 123156577386536) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 9371954912317672259668) (lf 15638257865) (lf 15638257865))) (node (node (lf 113811198828687) (lf 3195245) (lf 9445795929609149972560) (lf 113811198828687)) (node (lf 135802505339063) (lf 7527136352371890192400) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595533) (lf 9371846803936382615596) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191861423) (lf 6789167505832317108232) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12550660251) (lf 13087522846) (lf 12550660251) (lf 12550660251)) (node (lf 35738356146207) (lf 13690830872) (lf 35738356146207) (lf 35738356146207)) (node (lf 2023575) (lf 12483264570) (lf 2023575) (lf 2023575)) (node (lf 17114783927) (lf 1062953972912341004) (lf 17114783927) (lf 17114783927))) (node (node (lf 100616656707719) (lf 878304194132918326) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412128261) (lf 6862972508620426952734) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397716005191888) (lf 9371864826031473524794) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023743041) (lf 8707718976887310499876) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 92918464454789) (lf 3522881) (lf 129756331606096) (lf 92918464454789)) (node (lf 34637770743823) (lf 8264898028930557345808) (lf 34637770743823) (lf 34637770743823)) (node (lf 990906280989769924) (lf 7600923341861002149928) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846266603) (lf 14161362986) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (node (lf 11511056563710617518104) (lf 8855446040869469945872) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 132505178546321) (lf 112161863598126) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926084202605) (lf 9445561702846107680776) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 105014031999119) (lf 918841537642201128) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405471) (lf 927843783054671896) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 116561923440716) (lf 1007709) (lf 1007709)) (node (lf 1153056760913527000) (lf 114358739402766) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 57727112241161) (lf 900827140743299136) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 6863008537417445982238) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 8855355995265201438784) (lf 1925315) (lf 1925315)) (node (lf 1157564758318907584) (lf 6936804525309719674918) (lf 1157564758318907584) (lf 1157564758318907584)))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 7010609516003201613862) (lf 1106053)) (node (lf 10920724715757726105608) (lf 1080969474624847936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15503794375) (lf 9371765731446508404766) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 8855365002464456196160) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3293509) (lf 140753058660456) (lf 900799099506311300)) (node (lf 61026049777679) (lf 94567664025616) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 8855355982071061905448) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 14161510460) (lf 16040943787) (lf 16040943787))) (node (node (lf 13959831694) (lf 3473789) (lf 13959831694) (lf 13959831694)) (node (lf 12953526441) (lf 1143993478646038544) (lf 12953526441) (lf 12953526441)) (node (lf 8855446076609906966672) (lf 139649654702126) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 70926084186217) (lf 7231979435594699227144) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 8191210140077751713934) (lf 11544059948) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691307167) (lf 900825483422728216) (lf 106115691307167) (lf 106115691307167)) (node (lf 614427) (lf 123159127523406) (lf 614427) (lf 614427)) (node (lf 1153055660596461752) (lf 7674692289463813898254) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1409359877) (lf 3473689) (lf 8707664936990316838954) (lf 1409359877)) (node (lf 1400875) (lf 1008919579315667022) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 7600959365160463040542) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 918844283468480584) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797105876965343236) (lf 3375445) (lf 7674701321951836094524) (lf 9887797105876965343236)) (node (lf 1071961176664260774) (lf 8855220860888101011472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191291231262545068174) (lf 105564659515436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823917) (lf 765686706262343688) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 116558232961156) (lf 878304191582781456) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 819747494782369816) (lf 105015911211163) (lf 105015911211163)) (node (lf 134704470204565) (lf 8265069182209072152622) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 846766893925957644) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1351843) (lf 11678277678) (lf 1351843) (lf 1351843)) (node (lf 9371810785588483047582) (lf 1008922871206674456) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9224371956932425629850) (lf 9371783759039157452854) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658419772) (lf 8707800032884510294036) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 103366038880306) (lf 1006706695)) (node (lf 8633913990596238000266) (lf 9663873040) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 95668786282536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1144026463994871884) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 3490145) (lf 8781713133058793504830) (lf 96216999387271)) (node (lf 31339772796967) (lf 7527091316375616405520) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418185) (lf 7527109346167288709164) (lf 62127843418185) (lf 62127843418185)) (node (lf 61029808201775) (lf 8560027915313891016712) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 84628054252196339615170568) (lf 107215269134360) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685107373) (lf 11677319192) (lf 12685107373) (lf 12685107373)) (node (lf 1827033) (lf 123157516910646) (lf 1827033) (lf 1827033)) (node (lf 16443547861) (lf 15838576652) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (node (lf 140750441922744) (lf 6715389548831227346974) (lf 140750441922744) (lf 140750441922744)) (node (lf 1040479) (lf 1144014369366966326) (lf 1040479) (lf 1040479)) (node (lf 140204310388927) (lf 114360215797796) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 140750105870396) (lf 40133852274697)) (node (lf 130304812884133) (lf 7526983229984559317008) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 7379517376979811090472) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 9372026976508780085344) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600842271574581174406) (lf 3285391) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7010591510958326464662) (lf 9371810759746200797200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353743) (lf 8855364991469339918380) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452463) (lf 104462731952136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12617728148) (lf 878307491057238046) (lf 12617728148) (lf 12617728148)) (node (lf 69823216705591) (lf 1015832) (lf 69823216705591) (lf 69823216705591)) (node (lf 5973385241) (lf 116561118134336) (lf 5973385241) (lf 5973385241)) (node (lf 16577798329) (lf 1153035862406725644) (lf 16577798329) (lf 16577798329))) (node (node (lf 6715398561535624495238) (lf 1080963977066709046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 100066161770526) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1008908579434659898) (lf 843877) (lf 843877)) (node (lf 70926084087873) (lf 6936741474914936373286) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 8781505954281794551846) (lf 1597573)) (node (lf 101716168335497) (lf 1144021520621748288) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486430125394151096454) (lf 7600896314765679738910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 8855392024062220468288) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812294115631236) (lf 3424585) (lf 140753863966836) (lf 900812294115631236)) (node (lf 11142328850567594819598) (lf 7527046280379342618640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644900102929465414) (lf 9371954888128416448552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 14966833214) (lf 1941613) (lf 1941613))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638710399019) (lf 10603446296) (lf 34638710399019) (lf 34638710399019)) (node (lf 679955) (lf 819750798014988334) (lf 679955) (lf 679955)) (node (lf 111225898279995991999184976) (lf 9445669789237164769288) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 4362330129) (lf 900814494413422636) (lf 4362330129) (lf 4362330129)) (node (lf 140200551866551) (lf 105561438289944) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 123159530176596) (lf 1810635) (lf 1810635)) (node (lf 8523833403) (lf 8707800029585975410702) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 8781496949281563050026) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1080987066810892384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013061) (lf 8855355976573503766558) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892455) (lf 1008916276016054344) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270329483268) (lf 3359063) (lf 7674728343549600366652) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 102264245534736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 116559775957036) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 1062924286097981448) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3691241495) (lf 1080971122617221136) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029098) (lf 92367298560024) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9002984002601856041108) (lf 9371900848231422787630) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731804368) (lf 1153012772662198284) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1351717) (lf 878307492130979886) (lf 1351717) (lf 1351717)) (node (lf 4362592313) (lf 1144037459110920216) (lf 4362592313) (lf 4362592313)) (node (lf 8389402717) (lf 7822284278442500816950) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792886373586534460) (lf 8560036937906308562980) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 107764488110136) (lf 9597689991)) (node (lf 24741897609229) (lf 918813493921251344) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 783718702461075496) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040712) (lf 8855446074954330406990) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 113811198713999) (lf 3309923) (lf 8781587035567761784900) (lf 113811198713999)) (node (lf 93696104730989123407855654) (lf 9371765723749927010320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418129) (lf 837764097012875308) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090831) (lf 91268592222216) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3959644171) (lf 123158389325848) (lf 3959644171) (lf 3959644171)) (node (lf 35738356244535) (lf 927837185984806936) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728711) (lf 105565599039546) (lf 1728711) (lf 1728711)) (node (lf 2023667) (lf 1062950674377408524) (lf 2023667) (lf 2023667))) (node (node (lf 88858040197222780681601030) (lf 15033172035) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 7600833264370896437278) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 8855301948771138011194) (lf 2089183) (lf 2089183)) (node (lf 9445881518900173848766) (lf 134151425392676) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 130854635290686) (lf 79791760605864921497911300)) (node (lf 129754989961386) (lf 6420223621556246741008) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306155323595) (lf 8264961092519480180776) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789159081) (lf 1728524) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1140973581) (lf 3441009) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 8855337954478412857360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579145) (lf 1008900882853265452) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 129751499767816) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 120958896783508) (lf 1080971123556745246) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638307647519) (lf 918834384642424856) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101272277) (lf 139650862661696) (lf 15101272277) (lf 15101272277)) (node (lf 16443580633) (lf 7010510423617259749390) (lf 16443580633) (lf 16443580633))) (node (node (lf 8486322024707295297670) (lf 878307492936286266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 112160789856286) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 7600959383852160712768) (lf 1990885) (lf 1990885)) (node (lf 141304358904033) (lf 104464745218086) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 97867943788586) (lf 1597575)) (node (lf 128105521160357) (lf 1080973874818842696) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 7379562407478526738462) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1008911877969543232) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3391821) (lf 8707718984583891894322) (lf 11476787339)) (node (lf 105015105904783) (lf 774698309066784784) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644899552838074382) (lf 95669054717996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 15838576723) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 918821190502694936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728659) (lf 9371783754641110941742) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 9529573388) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6509764625) (lf 927836092177694764) (lf 6509764625) (lf 6509764625)) (node (lf 105015642808479) (lf 954873077803057176) (lf 105015642808479) (lf 105015642808479)) (node (lf 2056415) (lf 15033401440) (lf 2056415) (lf 2056415)) (node (lf 16846315707) (lf 9445480644649884631060) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 8707718980185845383210) (lf 10000343173)) (node (lf 102815948431499) (lf 1144037463741677664) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 8855392005370522796062) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 8265069198701746569292) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 3391835) (lf 8560226102284798001212) (lf 43433863553039)) (node (lf 133602945163411) (lf 113259361976336) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523155985) (lf 139649520484396) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080994217999302828) (lf 7010402333927667777544) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12282224791) (lf 94568939094040) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 837764092583575576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974937) (lf 1080959576402952238) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 936842186350477324) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348923200854310916) (lf 1080971124630487086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806492703664705601592) (lf 92369580261406) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101305045) (lf 9371810780636921724982) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186634616894) (lf 6936741473815424745508) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 140749837434936) (lf 10134610055)) (node (lf 59926403964941) (lf 79173158895632) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 105564391079976) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960214593576) (lf 1144027563506499662) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 96217938911367) (lf 3309929) (lf 9445777915210640457808) (lf 96217938911367)) (node (lf 101717107957911) (lf 8264979093723850162192) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192721) (lf 8265042159511796252716) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 8781397851398063046664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1532059) (lf 774708756708950046) (lf 1532059) (lf 1532059)) (node (lf 35738356211759) (lf 12482723864) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826967) (lf 116560715481146) (lf 1826967) (lf 1826967)) (node (lf 17114783987) (lf 936852081955274764) (lf 17114783987) (lf 17114783987))) (node (node (lf 100617059377319) (lf 1597564) (lf 100617059377319) (lf 100617059377319)) (node (lf 55530505183301) (lf 9371720695450234617886) (lf 55530505183301) (lf 55530505183301)) (node (lf 106390194929471084095537232) (lf 900822188377571386) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023841377) (lf 9445561718239270469668) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 92918464454791) (lf 3408193) (lf 129755526299716) (lf 92918464454791)) (node (lf 34637770743847) (lf 7084306408210998558736) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960662733) (lf 8264979106917989695528) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976939) (lf 14966620196) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957263) (lf 3252619) (lf 5435957263) (lf 5435957263)) (node (lf 35737953558553) (lf 918813497142902800) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178579089) (lf 102266258800686) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372022478413690945710) (lf 6936804508817045258248) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4228112399) (lf 11275624488) (lf 4228112399) (lf 4228112399)) (node (lf 96114251527134608588390430) (lf 864793387331960856) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843417) (lf 13422788680) (lf 1843417) (lf 1843417)) (node (lf 17248886969) (lf 7674611224670521081870) (lf 17248886969) (lf 17248886969))) (node (node (lf 57727112241189) (lf 1080971125435793466) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 131951999451166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 9371846814931498893376) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 130853024677926) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 107763548586026) (lf 1597587)) (node (lf 1044936279962468516) (lf 1008918479804039244) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754491495030974873608) (lf 8265006123018195828766) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241477) (lf 1144019866925105216) (lf 15638241477) (lf 15638241477))) (node (node (lf 909820593553129611) (lf 3408207) (lf 8781532985775163473976) (lf 909820593553129611)) (node (lf 131404458746023) (lf 6862972500923845558288) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 7600842279266732589100) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016382146554406048989228) (lf 1062950674377629752) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1243039678052057092) (lf 756694357259911184) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 103916399648923) (lf 1080950779503951896) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762089264516544363790356) (lf 864786794288775214) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363537) (lf 1062927584632881164) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 303139) (lf 1008913530458210348) (lf 303139) (lf 303139)) (node (lf 7084410014100092207262) (lf 1008918473160097816) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1728667) (lf 17046683772) (lf 1728667) (lf 1728667)) (node (lf 70926889558077) (lf 103364025614356) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 7674728333653995716650) (lf 13221666949)) (node (lf 129205167055019) (lf 139651063988348) (lf 129205167055019) (lf 129205167055019)) (node (lf 8560262142083443769540) (lf 1080950780309930014) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 1008918475039309900) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 8560172060188781084734) (lf 81605370723237347941498886)) (node (lf 1089973376418857106) (lf 9664692240) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62128917192783) (lf 7600878308063751618604) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856700463) (lf 6125057697579801018376) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3825410069) (lf 1597464) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860077) (lf 1008900880973791256) (lf 68723570860077) (lf 68723570860077)) (node (lf 581655) (lf 109963377180726) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 12616957964) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284316102818) (lf 12483584058) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197728441) (lf 756691607138664478) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810645) (lf 8265096208204882935862) (lf 1810645) (lf 1810645)) (node (lf 141304358985967) (lf 101166076067876) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 127555966140476) (lf 13356032135)) (node (lf 59927477723149) (lf 6420178585559972954128) (lf 59927477723149) (lf 59927477723149)) (node (lf 42336231399437) (lf 11275305000) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 1080980467123880020) (lf 15638257833) (lf 15638257833))) (node (node (lf 6420178585566483398790) (lf 3244397) (lf 9445804936808404729936) (lf 6420178585566483398790)) (node (lf 101717107859607) (lf 7600923328666862616592) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858316945) (lf 7600977387255553949740) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485263) (lf 7674611221371986198536) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12550627475) (lf 819744752982736926) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956079) (lf 13825064984) (lf 69823350956079) (lf 69823350956079)) (node (lf 9076798002143725928598) (lf 139650460008506) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249001717) (lf 1071961172301299724) (lf 17249001717) (lf 17249001717))) (node (node (lf 127005875314855) (lf 864791194952532022) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 7084333437505344225310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 8265069188806141919290) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 70927023611969) (lf 8781505953182282924068) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 130855843250256) (lf 110510650499205)) (node (lf 61027123585067) (lf 8855193839290336739344) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062963875027697860) (lf 8265006128515753967656) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726091) (lf 14966669354) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957257) (lf 3375485) (lf 5435957257) (lf 5435957257)) (node (lf 1405158271937331240) (lf 1008885489690476560) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 132506252353681) (lf 113261375242286) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946257) (lf 7231970428395444469768) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 999886538786652302) (lf 954870334661230632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117051) (lf 1008908577555300376) (lf 140200686117051) (lf 140200686117051)) (node (lf 761883) (lf 123158993305676) (lf 761883) (lf 761883)) (node (lf 1153056760913526968) (lf 129751902421006) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31338833158153) (lf 918841539252813888) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302198343) (lf 7084369466302363254814) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 918839885421969472) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 7674674288259443916838) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p36083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba6215855e85cf0b9c2ae82e8a34f16442c98330871b17441c6438f871e469a911c49d01c948862e587fb2421487e32b8168a26f144489b42d185a20c5442c8869920621a290ec50d07aa147290dc78b238d215e4878856a4331b8490b48af921e22bc2a152178eae1d6c30352158b9e47c41c5855d0f9544d6288913490fb21fc43e5213922a228e47988a2a42313fc2f1520f8ba20e5487651d98b8e0dd48ec520d86f2482e1a283c0a41305448eb52078ad213442eb52058a2a169a901c0d1004147162e58577238912ae27584aaa40317441be90eca3ff033c87f51878a22461a41ac87f106947f62dc84f50bbd216e47c885aa3f7230c412c8f9104947e63a9874f0c0d47de486890f23ed46ce8d9890ca3ef21d41db51f58db212928f9c5cf07161f2c2d28180a3e3173c1c590eaa3df1e4c3c88606a3db14543c8873ca3d70a0483151e98b9e1e541ca87d0a3cf0334253452d8a2214b2294c3e30a5147962e084df089e11f28f1c61b0d5d47862888528918f2324463408f8b9e0e7436d87ce811b0234003808ea36b19848da51698c6e186c8b451df8dc21b9c30351dd8f1a0cf43d451db8d9a1b4c30351d98d7a1ee28ebc5d1070604dc0c051d582a205b2890c1352241474e0ad80c102fd218643f8860a37715e43358784915346ec45451c18b9615dc8e051d18d0209128e7c8bf239b243c48651cb8b8e1d341ad87b6a39305742e890ed066204c409b82bca38f171c3a683730f6d46c63a6835b236147162dd85e0a38710142234901920624028e0c5bb0ff217828dfc8a912062232455c8f911550e361c6813721d946c62e3878b0fb246c43db91bd920246ee4818910a37322a44818822a36f1e543a885cf0fda0dfc3e55101a20224028dac7510b9e196430387930d9a1f22419c8c9106546ce4878874a3631f648d7c78b0f511ace2e586b2a35b15cc3c041b3806a06ca8d5c5710b7e14aa421c5bd07c614aa405c06f108623ec40551a98d0e1bba8d3c795234b1d743e551098352191c88448f78ea623da8d1c5fb0bfe045c15f51a18bfe17d402981ea90532324414519f84961aba8cec7b30e021b2a8c9c63d2325466e31186b4a333026c2d3516f835a45ba8cbc5790abd12163218687090a07ba8cac5fb0d5d464e02c81eea323037c8c7c0570abd463608a82b9835a0ae28c5ca7f14fa1f8454051898c6e1bba8c3c5b70a5946162bc86710f05460e09391818b7e05b28bfc1ad0e760af2443c8bd110d45f630d86aca2f7453441c51798b1e05b28bbc5ef0bf61ad28bacd4f06da2faa31cc6390c0d1a7637d869ca2e710240105171835a17d42fd81ef00260b028b7c011003207bc2fb82c0a2db15c42af516b886a19ca8b4c7170ce5442602f81ec91ef191c2af4787807e44223bfc77f0a961e1a46ac8f711a9459e33d86ae82bf05840af8020902b23f440a5165870a1bba3ffc7ff0009458e1498059048a17d40f751618d021aba8afc6270d5d45760be80de91bf23dc46f50e78796185c28d83e091b7069c87348cd88f211c42d3469d8cee18c434e41c3834e070a34ec69d0bd2236c47d88cc838718840e1515b8c4e45660d381c2a2af016c2af43fb879a0fea8aac05f0abd454e02c81eaa2a3079c0f480110bea09228a7c62b037f069c0df4ae9834e2ba235bc1a70d6d453647d8842a297069c020862d038520064008842a2930f3c02d84a30c82103a8a3c6ad228b19f433f85a6909b05942d34801900223443284845908a23f442641c5834e00240e25143834e07128a0c3cd008218b41fb513f879a010431683f8a27b069c31081bea2771a0435844858022091223fc4850b1e11fa89cc65702dd44de2b891358b7e14b2899c81711ee220a57cc737057d06f60d381bc95eb069c020862d038120ee47b883a95df185401881b695d71a2c04e824695d318ac39b82bf00160712415c6810d691ade15c82bb001617bc0e246b38b6e15bc2ef44c98d6617b435b40e7921e20aa072c0e50022039a25bc4b709922ba426384b115f112de25b8ae915de12d457544b795ea389425b8e2a95eb133c2618e2095e706b40a98157057d132626a84c9097a38e2574caf315ea12ec5745131809218cc0e9512f9db63b9c13f8ef0a25b3b6c76782771dcd151e2a3854522570554894c09d0b4d09f67738eb304fa3b6a893c0970d020922892c67b0ded22464798890a247172c2ba84fb0bbd44860629118a23f172c288856f0abd44762e585770fea178288dc013000e049c0b4511982a205fa87ec5cd21f9445e14a9114886b10d4213855ea22b1a1c37851138d120912888d1050dd9443e19a910d8f321e5c303510b82b60082224c407081207ba221c4490a92110a884c3cd0a4e18a41fd5107834e18b40e24b1984ea02cc58c51058d0a1a0c2d34b19961a02dc58c465782a605540104655920622a22f3c6570bce1952881c15b013d440648188c09b8337043498dc2914b115c2564807900e229287fc5cd080a113c26c84a6a1fb101425550fb8f2a1f3287cc44f08f543de7678ee303f63bb237ac68704911bce37a85f50de543d63ae83a4a1e720cc4648916a1e3090412281570d120cbe34585a686430c8404d8246865b0cbc2d2832ca1df0a840f750ed82ba0602875c151030143a62ff85ed21cf00f40e250e5822a0af2871c19f0365) (ReplayFast.packedGroup 6 0x189424052f181a2035c010422f80b208ba87cc4dd21f14bbe3f487510f094bb620984171dd54bae3a887c8a5d30ad439e52e78e9a1eda972c6690c0d4b8e31683faa5c3228c46252df880a141a96ed1cd113a1e2c35d87b50a7a125296dc39b03014b6645189150f7549a62dd9268a5af171c096874d1006245c3da52d5891e484c3da52d38b7605b2968c55d03014b3e01f8168a59b168424152cb8076021a964c6710cd20fda963c04f010d4b161ca92c38f2a1f2a960c913025a150a95fc8a310614af635e87b8a5771e2c3da52b9888a4ade2ac8784a56b11443035273872e49ca474c5850f691b3e2b788e888ab115436784a4a56705740c352b1806e021a41cc7ff10714abe403890889434414250845aa55b101425352ab88a611f2954c3ff09214a9e3118782a54b188c35752a388a2169a950c5770fea179294fc5bb224504ce09c8132a53b15dc8d5529b8aee1fd42ee52998106042a92fc0830af219c492f5297a426123a94ac3d50a3e11a444c88aca527125490987b8a523049409180210182040a947c51f0caa23042eb441b8b620f5420d851ea51b05440b4528b900e23d290fc5bb243d4a2609880208f6f1e2c3db528782fe05741d052858d261c428dad1b508894a0e31483f6a503113c252527f8d7e125293ec57724f716ec2ef5279889a124293bc15124eb16fc0b4411982620462402d1050de117a640285e8a4e7075c17752398d0e091a883c041220d481e226848ea3b3083417651b58ab21e0a8cec5730efe4784296866922a1458e2c287aaa2a300fc1fb5131889e129a878c6bd06e21eea877c1d705cd3b5e23785a695df1aec247490f8f164762481c7550f0523f6202843e91f700dc01d852a91f301542af43ef87de4782479c6230c4a1df42ac843e91d316dc2ee413382660082473c4b50d2611a4247889d112923860d590f091bb1d3491c48d98fd246d2467c631233923262718ed68957173425541b38c3206ca45ec1ab22a122ee0d59162890b06ac24248b983fa44c243fc19f15dd073e0d081ce845f06a487741d38342074a0e8c1a103a1068e0d1822e87bf0f2c1ef43e187960f820dbc19f036d12462e284908a431434290451d8a1a14722ebc5c30bad1ede2e387b682f317240bc47b98b8e1ee23dac5c70f691ef62e387bc892f171424b44958b8a1252247c5c5091d124e2e28492836b067c0da41b1833e06c2437c87f10dd22c646488b09007232440148939192224a440c8fd110122de47e88dc913323cc44c484b91e6212a2a1c8f90a85043e47c810e9013240c40448979206225a40ec90f10390136487804c90cf243c433484f921e213a439c87311d122d643988d8911321cc444481b917a206a408c8bd102121c6473887090cb239c432481f91ce207a3ffc8fb0ffd22ce47d88e08bd3233c2f4458991721622458c8bb0b11207645a8588901322dc2c445439162150a401c8b30a85043e40e810e809b20240264005900600120eac1a103a947f62e192068a5315c42de85288f77171c3dd51ab8b9647f2873c511235500ce01990e6a32706a48c951538352454a890c5d1224144662e89118a24f06ac8934af9835a2be2224c1a90891445e3219116a22706ac88950fb8b9e43ea452c5cd11491bd60d586f487e70f341f943f9879a0fe239ec5150e790c860d583208233145c08c41c1834e07020f6c1a903d907be0d481ee848306ac12045e38b96178a2efc5cb0bbd17762e585dc83d706a40f541e9835207a20f3c1a903cd14c628885308a571444295452f8a2214ba22dc3d108b50fd61e683f487ef0f341fb44a78b9a129a2f2c5cb0bc9103e1e7840e849306ac12442438356090a123c1ab048d09160d582448953173425444a58b9a1292256c5cd09591f462e787d08f93173c3e447cd8b9e1f3215fc1ad057d0b060d682c0857b06b415e42bb835a0aea872c1ad21c906162e8818482ff17440bf41818ba206023e5c5cf0f951f3e2e787cea49315d492451ed8eae47b2575c1ab15d549c62dd92108bc3172c2ba85e0a4df1f4c8e2526d8b9615dc2f0526b807611f2934c33902d9499e278810aa4cb054409b8397030f17440c350eb8ba243aa931c4070abd49862e08168a4bf10142728446a4bb00dc045925b8026049a92cc44f0901495e335877ca4ab032c0ae8391030717440c152538b9e04dc1cd90eaa4a316fc0928168a49b1734202855ea3a717448e9442d885a157a924c5cb2491237e2e585790fea4932441c8df1105493e484889b9192226a8dfc73f0efd106e8df841aa49b13e42f2524b8182031401052498b7213b42ef488f91f2223a923c227038e1ae4153524589623382486c90f0b8e24343db52438f1e171c1b3874d0f6d48462e59210a3cf174420284e523cd46962e8839b2349490644e888a8a3f143428f523f8b961782210c3ff084148f63a88780900b001445e8804a3eb186c303438f8b9e0e3a76bc40523e9224644888269d973c4476581f71dad2276487889ca47718dc37651d18356474291cc371245544b6035912ca46f473447552358efa47b48da45298a2214a2421c511108548ce1f2847e91e323cc47852318a9a15743c0522f8ea619643be522d9dce3fbc0fa8fc2a1db174487650f79fe6081487b522b83920b4a914c91510a723cc4295227920221da912c44f0b4d)) (q (ReplayFast.packedGroup 6 0x51d61c38e4ca8e71b243dc547187fe12e4248546f8d7e12fc249546d831a064c5c6532b8aba1f243e58643053e0b940f74e398bfa509c99586ec9c5705f41e34e259c56389425c8e389c43132c7104e23896a12ec7114e21897e13447104e2b89661314715546b8cf61ab2a34c0511e65519e36a840b094951960699102a8c710e430f803b07f146d62bc91b4a8c3186c311877ca8bf15a425c85d6a8bb044c04a8020a8b715a4a2cc5af0bad1a76305869ca66b1e3c99a5457826e0e0c0c2543f897e1aec96c87b50a6e14f42eb92e1091d4b6648a89171146231c24785350bad400635d8aef0e9a4b627edc56909a224327e7cf3f1f8209748304fbb84e6090a7d7c03b0c3e10e41fb4ef98d02189c13186b09dab098ca1e4ec79daa3f547d781f91d8d3b5677c81f303fe3b5277ccef903ea4002767c8f111893b06760820303ee3b3a760d43f1d813ede7e882591e993d2e7e782591e953d6682f8f4504b23f2279cc6d90a061cc2799c03701153c9e79c8f591e6609447934f5984ae3eda79ccf591fb6093c8164f2b9e56094c12c8fba9e573ce41268f2aa8ab07dc7e05453802a005c90b54518e0e182c34d544fa89e514450b84cb1421514626884c51441513e5188a150976289aa26c29503d1512e26d85dc9f6f09747db544986ca0d8c5ec5447852a5102a22c2291f693ffe2ea8ffea88734041148d58a8831a1c121543f83fa3ea279dcf3b049e3ef2a1ec627037d08be321822ea87716dc2b7923ea87350e426684d7174150e652a84cb149d50de21f821b088150d63e687cf0eb647baa19c5ad0bad50c61c5924aa85f16b426585d6a85b03640698020a85706a40d38220a85300f4020852aa84f17e42fe86f0a84b17b437854238b7e4782a10c6d909d61cbaa0fc5af0b5a360aa0ed41d0d2a1a4c655541d9b06506e34b8cb4a833055c0b654178b0a123aa0ac1850b46156c2565413922a228c577541185761cec39c87caa4074f5493b90eb02a2060c09281352405503e2c885930665503627e866f088d502e2ad8135094e115c01048438ae2210aa04c2450d0e1a0439654078fe250161c583c4a8070dc494b41718b7e04940b852978d920ffc22692970f79492e9ea924aa8030cfc6cb53ff8c3608828c0c6572301492e925910ba7aa06140c1813522154ff690b87cea7f7030c0638020a7f305540a993f780fa01dc010416782ce164c0b853f58f1a1ea29f9d1ef24331f2c90c87cca7e30d141e253ef832e2ab29f6c0cd020d4fae0418108916b194c420c8b510814fa62e0816aa7cf12fc48653e583de08829f1c37d07894f8606580c10de94f7e3c7890ca7bb062455d53db82ba060a9ecc40d0192129a9ebc4fd18554e76041939ca7ab05640988180a7a722241ef411982b20462900c13124014f46329806f279f204446b53cd82b2169a9e5c49d0a0d4f262268492a78f06ec90b5289826a4a22577c4c7089a0ffc57753c386fa0d0c1e24e4d8196060a2f1c5b90bc51fce3f993c29a5f393435f8d2ea78b0e1c0658184a7874efc91f91f38a9615348f953c184e6449c13453bf8b2616441c592d1277b0e2c3e553bb8aea13ec2f245e389ea178a9dcc78d0d261eaa9dbc0dd03054ed60a9845b0b4d4ece05e92bfa57e05e29d8c0bd1ef14ebe0ab834502d54eb60c68b66a757065c53548b1916224229d4c0e909d2037a9d3c363045240f29d2c241048e0a6c3c987d0a747065c55f53a19076205a9cfc6990f554e7633784fd08854e6e9cd939d20360964798539d849a093c79f539b9f823c941298fb4a733044409d525b800e496a9cbc03d272b18ac8a153939a06356c1148cb2a723002400c8126a71f2d5c0c68be8a71b040c9c5c0b102f14e2601f83faa70f1d349c2c7bb239e175a9c1c5ab0a414e062b185670aca2e629b8cab517de06245ae4c3997564dc461c537f9af24bdc6c2537d83224dee0c68a46a6f309348125377899624329bacac1032e2da29b9c74d121b24342eb537183122bf29b7c18916c54db60c68b64a6d70454093536987aa147a9b3c18d17f14d9646385d6a2270cc4889832ca6c70024122536189ce178a9afc23106654d762e0816ca6b708e4303486190c22462873c3eb024a439a9acc6db0f9d4d5e1818755267d243648688bea6ab15e4335843ea6a718f40f7535189ee04129a7c009010d4d361c083c2a52b159494a445f88be20729a5c6bd0f754d2635e8712a68f025c01048bb812e22ea9a2c4a72229457e340915ea57f4afc24a534387a2169a9a0c6db21f54cfe3fb91baa67b1b64252533b87121bac3e753398c6e47ba99bc55d030d4cd61b592bca66747bc3e4533183b20872997c623265b19ec303532b87121f2a994c7ed2479221e44383dea64f1d74372931ca273002489c53258f2a0cc289cc5c122714c8e15086f0a64319c43c2423f847e0cca98fc5c10b4d4c761c291ef0f9522264448840a63719b43bf53198dca1b7c30353178c4a0fda98ac15b01a605fa989c6bb0f16473496e87b901620d340c25311881e157a987c5bb247d4c36097921b12171d342a1891290df21bc485530b88a6120a984c7950fa14c1e20284a4a60b0a6c88a5303889a2072980c4f709014bfe3a7873ca5fb168c24052fb8c520fe297cc3ff240d4bde2d58563098a0f5494752f58b82479422792f387f2) (q (ReplayFast.packedGroup 6 0x64c53040738a1a16c4404400180e6000403a55798dba4c1a4b0c95f12c200824b8c97112e60082abbc39121d955d606792ad89ca4ab2ab9c57509c2177aab8cb21031e295aab7c5490bbd55b609b839721d555ae35d84b50e2155a6521818f16154fae27e93eaaacf13a42ef85490a9a129c2d1817ea6d316c49b44c07869e0d546035565818e01dc08154a78352529aa1fc7db287d4ee62da93b8a74b025c9d252dd8faa4b72250c58f0941106e2b2841a91e7186c479552d860e54b2a50c35b294138967108e249c4712fc71150f18e9a43c2980c13102fd243e3ea890e8a1f1704980410f8a1e043aa84c5ab2a1154063149500a9ff1e2ca7f544d8c865132a25c5b928954cae02e932aaac701449cc546588ae5192955c5c125554b6e09b92da9193173c46441b3833e06ca242c2950909558639c85fb0bee1bc439d87d0aa0715bca8154178d76505c3dc475ba3fa134446288f10e291d5e3ad875723de476c3e6516d8a2245b2aafc4b907fe123aaaec5a709430264250555b80aa10a420748e7889a16d44735471889a51c2aacc78f287d555e19e93b89c9b0544726555582a251d2aa9c34904dd5546083810301061402aa7c56b0ace28a2aa6c7f7079155161a483c8934b55144d28a230d2e28eaaa5c5fd0be254e43579549879a0f442e084f708f94d969b28908aa8f15cca115545aa8a1a4c34c89a2aa8b288434a8994aa731704a9d4fb18ade16dc8f04f1187a217f41e785f909d254e42534ecb9e223b2c0fe82031f61550e2bb8e398b7248fa513c79b0b4d25368e083cd0bfa17c435685c107a21abc23e84af069205b40ab85a50d1e180430285f9129a0634a998a3113ea28d48f2950f0f1a289c71c8a3706da1aec3dc953f922a23c4388494d879a17f42f886ad0b821abc1a4816d0b4a2534a9991e51c7317e43a887ed1c712536a9983cd0bfa17c435685c107a21abc23e84af0692479427889db0bfa180430285f90be22534a878950929b05b40ab95412a7e22fc8e6894506da1ee44a886bb129955063c7878b13f154fe4a9894f28b62522a9ec24904d154ee1e683d1090554e606786ef094954de278847caa6b1bbc2565533aa6624b40c4894eaa6706340c8891a9c7338e43e450118d9226da7f1c6bf0d7626ea788cf11202207d47f155318a260f3c3b987610abd54bea1392eaaa5b19b4111552b835e3c9c12d8f2aaa530c9c2d34fbb9f7609aaa93c3070791287618391589427287425984c51425287650e84b914215496275952387a20f3c99e5517801e005c04584fd01093b067608eed1f9207d47f95355879a0f3c9aa550faa1e1f9c3f086072a2e2832a90c5730b7e14aaa8fc9732a3b06344a9551b8ae614aaa8cc513003e0f3c00b813b0abd545e3ed87e10df21f4c3038a3f0ea2254c0cb818d126225cc1c581510f9e060ca3a80cd284d54560c68966aa27062c4b655118eaa1f3aa87c9d10c0d28b61bd83c49437289450d83d5145954363f492eaaa1751ac356867d0f9154262b185d6aa0f133c94248fd89c623f2a82c6b90c961ca2a81c5b70a55540629383f8a9ff1f648e552e587264b0a3d7c65f25c91e9e3d3857d0f5d53f634a8710a8ef025c3439476a9f706340c88a42a9f3065c52e54f7853a0872368c6d70da2181aa7ac3a503ae0bb2a79c007001203a2a78ce17184606345c754ef977631fc0c68b2aa9db06b40d58334a9d71cf430348b9834222e2a74c5f50489539e4208650a9cb06ac12385fd0041538e0c98b70a9c3062c5e854df8316064c59f54dd8876022aa6dc63d03d139de7388e7704b23a2aa6cc5cf0b9619b43fe54d18c42086401c81c0a98f084ca6348b391662342a52ce6b0fbe3992741c23504665344a5281ec9cdb3a0c73b81ff1cd9535e1c083c0a9ab02940db54d3831a251aa68c5f903ca008274ace771cda080c74a54cf8c7a07b2a66c053009e0aa2a55c5cf0ba252aca6694a1293f527c61254cda956173c2e88bff1b6e532e1b68da0a9933a0c73b81f31cf5531e31e94c580a607b2a61c6bb1a5153063648e54a97f190c0f454bd80b2079aa5dc3751ba552e673d8e6d03ea39daa5bcd19016a2a8234fc6770d3d52d63f287d91a6952ce68d87d71a41529e31e94a6a963014c0f554af80a6079a8bdc63d03d520ee73b8e9503ee39ea0d8c83b03613a6e20885009d1f45eca4b4e739d3639cc74754ab8ba252aca56c36106b60d545fe54ab8b9e1744a558da706a6301aa55c5cf0ba20d3c1ac8c14814b4e8405254a98b32165c2e785d107460e9c1188334a94f07aca52c0170c0d528e1b68c8497830d545e054a186e60d9c60454878526521aa48c0492921527e1b28dd29ce709d414482851ce6521c73d549d8fce1f743f18e68a93717342e89499809e03a2a4bc04b050e5242a4ac36118f1524e31b85cd0b9e19ec38b86eca92318d40e9548f8d46181aa46c0970de9322626084d71911522e02780e0961312cc53c4a4194822ef4584819714b52906a45818d03222902a45cb2d031229f2a44c64322a506c601681b0a90f17342e88097290b016407442cf9d063a541008e76859b0b3c2a082cca90715e40455481812e0a4c122547f805e0f7c89980a6916b18c430888b528f94c8e33d86430e361274991547d805a438aa3dd14107ee00ec112547988664502a3bc29b0489) (ReplayFast.packedGroup 6 0x1a54b3e452b8b9a48921f8c3f10a5555e62279578ab6b0354ada56cb9102234ab64c5c10d5609cc3168482ad8f019c7755495889e136498350f98b42120427785a50b4252540b7445589ba113ca3385cd080a115490286a507ca43e2902c607221a4812b62c75d070a1f3a99ec44f09ba4cf2b1ad63508f95b0e202969cad834fec08156b5ad6a2442b5fc6b9055143ce8798178abb716b4aed56bda3da476a450c8a1111e5a5ab5dc08324cd5ae62638aef0d7611341ff88a125aa160c2a147578eae1f2ab5bc1d704395ad64348316ad67552450456b190a60a32b57c62507f55ab60ab94ecad570a5c13456a987aa2e9aa80c4af020d52562418d09807e5402030c1dd00c121ce1ac8d08909321cc424528386a65252296c52b250614b21edc3db0bd15a9e01e81bca5eb137c97a56a58206042c27280e8ad47040c08580b1095e12426d3c3611b4d5a860d681ab06595a7e01e95c2ad3b033c36e84aaad3716443e556998d5209cab4bc3ff09621072b4ac05903d948ae097836f24555a4e312862323c122460a3889108415a4631286aea263137c898568f86d23482b46c18d17115a2e2fa86aead13055c1a2935ca4d717042d1926b0cad5a1e1c283c6ad0b168c0b656838bfe1abab40d14b090559fe79e8257203149fe1ff927eacfb0cfc3d5567b80fa040a8c7c05b231d59e648488c723f959de27b810a95f72bec57883d515ed4bce979847caceb13d4359567389ee11faa7ad4f505d534261ae8d08ace313dc083566f8896557ab36c44f09be1202279c5b909e6177ab35c05901bd59a6234963d0f49599e2ac87c8a5f312c497c5665a4b64ac28b9c3e30ae245cc03c8440a3bb16cc8ee556f8b72136cab7928091c72204471566389b6177ab30c15726b9597e1a5965d8d521202af1c4f52bc5596e2da87ab0b0a11a2b2cc4fd0e61595e9718444a4f312cc93c54cb86e6532ab2acf4d1dea03b47c25653868e05bab28c62507e5489e91383b6a73f16d41a0939e969f02cc5a75229a4520a325a7c0b5169d593e2258808ac9b1b742545645a28259141fb445b8d16116ab25c5bb2b3159263498697152d4d061c99340a30f15bc8c356478a7a481a8b9c3cf22e55916312826aac87189430d843eac830624558480d902a20329acc75d07324d62b1fc75d0f914f6627493d8ac7b0f4c39f8fb0ac7713a435951298f161e346e947ef8fde49c2470d12911c158e62268072ab5316d4ad456298b2258a2b1bc1d9044158d62d1816e90df1e342da886eac67062c6b450fd89ca43f2b18c4b5017a436ab17c6f52bfa58b60aa85a6903b228c4564539889a227440e8539240d44de36c9136ac57042c24e8102ac5316940b754dfa9be329ab13c10b020613ac074562583162d8ab11c1ef0816190c256562191ee07b2af5c5eb2bd5587e30085fd07a2289a8c9c21d23260892a9ac5f9079e17f41e89534ac3b013c06f561b87124d62b0cc43308620894971c04125c5585e1fa803f02cd58563408248ac270fd41f991410076187c11256118e361f222c4c5430b11583e01e9158ac1b0a5c893560b807a574ab04c2290d2e408ab03c5ed0bde1e6ab02c115057d580e0f381e900ba23dab00c56f230e4a0ca8155ff8d2e028c7a355fd813a09228b6c40922d957ee57585a6abf31a04123533180ee4cc2afbc1a7035609a2afac34909913e967d2836d06ca37127d2cde906e6368a75ecebd1f4956f6ade8bacabe70db45b455f182ae1e5419955ef8c4a19fc35655ed8d021ab2af5c5f50d5957a601e8126abcf152c2a682eaabcb102403d8444abc713a422d55e18f1a1e2c63c4ebd827e050c75e55df8f1a1e2c6f455dd8bde17ec3564fa59f4a04f477d55db889a12cc36495d9a5b21eeaaebc681048557562599432aba7189c8a155d1860e088aae7c3452b9b1fc4ad955cb81920422ae4c0cf020d571e3f883c6ab8b00f42f59158ab8718ac8ac513789d612a2298d1370a61570620684acab7f16fc2d355bd83122bfaaddc6dd019e12a2adcc3850fe20f12adbc231054d56d606d8020ab670dfc1e255b186fe43eaad7c229204956b61a48166a63b065c53046038eb2180c2fb87f12639295e0c88a5690df56a419f822910dd56a63c695a8ab571a843034f399e721ca2437c86f062d56a619f939ea55b02c495655a786fe4b0aad2c699014611aaabcc4e32af127a6066911893cf279c4f48020a5bf111496f8442ab471e2c48655a18c4a4e22acfc4a9095a10142854531a28214c2acec229062d566e1b693deab33055c1a3816c9b4f0d641a98da6a95b52b46038c14ab2f1afc86d93c9a5161c4286dc6bf27914336003800901bd3e9e86d8fa70a36433247ac123024a008244dc33d067632d2332c89b11e9196e32d866523dd56561c987952151564e6118b8f26bf062457250a982ae0d1c9af509182aa05b2816c9290312259a813d027206e425c18890a8a04f4244816830d204d4246189830f2121564612385ed2285563e1e785130abd4ed600c85172769563634b8710ab17103428055899e7a118c82855878b2216940b4558582aa115c04f5583835a06a417655818aa2145415f82ecaaff416c832851b1f3d0ec682b83b120cd55f6abe83b1075e4162abed04d075a412a603c353180d55ee22384410c3e0fea03ac075031e066c5fa40759576)))) (q (q (ReplayFast.packedGroup 6 0x105ca3f57d79e8a03e4776496582a2259c4b2865690e70d4c43954d5812203bca6a57d588ce51faa6ac25d0c2a5352be9c2571f695a2e2f5968aafa33acc07c8f169a1734445ef83651a155f3e35e86c919cd23860ab832911c15f368e08ca6af970e3cbe4d73928821f22be3c57307f1465e3398755232d3eb60ff81f91f595f1631b867b2a1d4afe1ff84bd016a4afabe1c71d2f3d5f060ab832311c15efe35d84c30f16541cbdec8eb2f7722748e692070a7a1ed2bdcc3030eaa0baab31c5b92cc55ede2f5863d0e921e0a9d9c3ff27655ed61c383c4a49f493c3d657b3922221a4ace57b1870e0f02bd7c569098a56a4880d10128654ca63f687cf26521f2c3c286e70c3a47babd6c381078d56763c6833f2b395eaebd597ad0772415abd6d0712f570efc1dd904ca57b1e2c95e57a98d92113496c9472af4f46942d292da892f14f424b57a58b764472bd1d2a30c0d5e8602f81eaaf3f23643c8950caf3b5d2c45f579b826e43aa8d9d1b3248523ee9c8925b01c514b647d852caf3316dc47d9600af2f186c3bf57958f161f543da5781826e0602943c24506f6091a70ec7510f9d38663e182a30de5385e70e8e151c321f5470b4f2b8c3e0fe2791c54d05be185a747c7e519d9238e31e8616907b238c1ef481f8d5211fa30bd10903da01742af41b59d1e06d221ed287074d067e00880090109047e7938f2b04be095479140a1887a0232002c51b033e185c1e5883d036e028440f800481430284bc0811e907b146c41e881f903e047abc9c5a5030d45ce3ec96e8a1cf042c083816d02ce01fc03c945c908713c4873884307c64aac091917311e95e463ea9506af1f0d248ea53618ff64d829dbc387276d5e369099472af170dcc8005789a39a4cd2bc3d1cd113a1aecba581772dc95e16349959682b305640bf57838bee0afaab3c4e92acd5e0644283e0aeff329c5998195150d55a6ab4819503162972bbec1f51ff501d603a8beb156206446b4577b96c6291c0cd8b58aef3329c0ca819915255dde782841721695dd62038444aee715e42bb850aaee3004c00c80e2aedf0024bb7573786f65cdabb7c0972de95db62269558ab971394ae54e95ac0607a431e8e94aed7025c1245769844a087cbb3c05303dd5d961ca815d258643ec2ae9477030d5d8e00e801b00224602bb0d15b04de06f2bafc03903853fa668094432ebe0d8c7f4575f9a8e3404baec1c918b95d6e04b8240aeb3421c3819080aeaf052c097836502f15d562e0844f09ba597222ac5c108a95d4eb4485bf0a2217440a8912123aa555493088f50692030422991032e72169ab9fc047004a03b4037555daaba09ccb068268aabb00f48ad915904de17b404b82970491096e12d973ea66f557499b57518d12091aba7c19112dd5d362e8815126855d2e44e91cd2e595d260e4828e8d8b473444e86c90d8a1ed2ba3c5770bc95d16a8d8748ae870244054574180a6082c0454fcf82a2060a12dc25b1e8e09647e7425b84b6097479f573f9f963c9412f8fcea62323dc988573d802e0054009800701b64fec281573b8e9a0b4ab9cc68904855cde1a183c08e6b1cd4b038748ae6b1d343ef890cae67144428a8748ae6305441a2816cae5f1d743e8572d892a124c29e88e8ae570e3c3ae82490d121f22ab3c0cd2ace163c2c984a70ab605fab94c7bb2426125a807c3710392403ab93c7950f915c6e16c971aae4b055c8c15723804a182c2339721882e0f7ab8fc3250de95c7613195d2ae370a7410481e6ae33015c02d855f0ae6496ab8bc195194d48862dd9220ae2b13fc95057138aee1fac91f468b8d160912b88c0cd193d5c3e2bb87eb261d5c3668f87e11a3936ce6d987e11b69199e333865d23dd378e6f1836d06a6382a6f1cdcb06c2378ab7fcdd30d76373ab50d6a10fbe1f9473156a19c221f5c70955fdadfe1f5c3f28df6abdf1ebc3c2555780ae4e62a56c5af0fc248921f7c7470ae60fba86dc4b521b5369e6d394aca7071f8caab44a18b461282479c57911e54da62b19382a5d31d64974447188e257ba980c56526d145c60ac9300a2df1a2cafe42e385c60a44192916f22e20922741c1a91d054c4e3ea93129fb71f6c7ed529789624a5aa01c74d280546060b89180a81704c4a05530d8b8e4c328e4d6a1239155663ed9558aaaf16d4aab5691ad2211f2b0dc7510fda586ab85c72f08ea1ca2b84c53d0f795c1e228868c8e6f1cdc3a452b78a924ada9a6c30326995c16b8287df0fce2c12b82cae70fb62b8a198c331066a0a5c1d3570387fa125ab80c7270e4211fa9f4c157068e4fa2b6dd6db17695bfe6fa87df1c695bf61c99308adf71b6ca8656f98a2e049ab7bc62b0e915bd6137915b04d15bce00f800f024d5bc608a95e8addf188446d56ed8c461d22b75c6952dd31e2c3d556e78cda0892b3ec6eb2cf948ce2789232adcb1eec29e9416adc71fa43a8923d0efa5b8633683089c3b5b8470f87e11c395b863ed87d71c355b7eb6f8d9f0fc23672b6fc7db0fae366ab6ed6db17661f845da56db8fb65b663eb8bb0adaf0be446e56d5889e5702b23c4df02091b162599646817302e436285e89b430da46d056d388a6027a9a1c51326855b461299024ad9f120c23f844f0a1158463929610ad9b16bc8d7567d819e137c254c44f0951594e0ab9652910b207c44252258f1a) (ReplayFast.packedGroup 6 0x145c9e6432f865e0cda4d1c7530cb21e124d0c7530e9e266a4ced0511f8e07cc7f8499b8e624cbc397404d809a4b424ccc12d2dad26463c287550ea61d3cbb4862b272a1d242df9428931f046c0b34985870e0f1a4abc37106ce326a428c1971509180ea7d84aba9f22c2a026c04d196909f60159720809b32c43f28ca70ea201343e9827d0f0a47cc661427d99621f9465387e10ea212ac02687d313321dbc301885104fa261400a81a9001a06ac4d0898312ae46ec336838b131e022c8968c44930b18743e9874b07162f1213ed1b70ea2173c02687d3002e007400789a3130a2564ac78241237619b41c58e2b1322022c622806b04f9214665884ab13320634301c61d0fca329c8db87e10ea201343e98939126e2d0446c874b2f3e46ec301834d07161ae436c88511615266665887e5194e46dc3f084ab009a1f4c91e857923e60f1c1a683851332266c49c893716622cdc585984b16725e7c0a586b90db22cf425c93b2933712ac65887e5194e01343e983c7070a1f8491e91f3133219b4a6d8c45031a2f0c4ab8959178e5f0c17c81c91ffd2666c248b40913715cc3c248559f5a3b4a428cca3194a17540a5812f192e32b49d98ca8904f13c4240474b8ea2387499c87ca8d8f1f4c1e344ab809a12ac3f087e5194e60a46538389009a1f4c5a089a113461d4499491f3309112ae02687d3095633c465386c387120f1a255c6c309562f42361c7d30db60e740478a930f9912aeb0d94de809b1f4cc28804d24de1b0c6538cf109561f9465844ab8ea2023c2558cee8d876144026961b24de61746768b41309255540cb8a94859b3fb47bc827920350136c28970f009a0c0c65382cd308e01341818ca7059a1f4cc2887e52f4e538224bc5a503010136c2887d3092e2144653804d059b2d0c3f28b3e809b3a3c6228497192e1f4cc288851194e15cc2bc877b0ac215342a4875105e6611c3f28cc119ae33ac1ab812d00d616cc0c5977917a24b140a89119019a332c05894bd19ca013442a88291126051c08d92612ffe3382026c3ff0b8a01ac09681c9133226744cf899b0ea20a3c14586b90d8e1b0c11592eb0c9247bc304804d028e046cac3404d8a1a07244108823104e215c02688af0caa212c166874b040e0ac42f480350062147a428d1f3199d125ec288e8f0fa6214424b8c9690a3173ca5f9603100f16749754497b0a21d447478c4505e61f4cc05834d1136569cb938395194e1ae467886d9092e1f94255c19317a9125e6608bd119ca072409784ab051e21544288833100e216c0bc82d30b0e125a44dd80b30a2226c1c58ccf9962330ec2c8b3291373a3c6228ca730c61f946618ccf03920d2c44d8fecb0c7311466081c9194e33bc665833d06963fb2c05d8511d1e31143e9980b194a328c0e483631fdd61862d2985f8b2205b2c2eccb10fc232d2c2dc29f297d61660c68bc4b0af054cc2ac037024d614e01f83f4b0a31f4c8e292d0accf063459a52d199624b4465b53bd86fa4fc2968c7d7196928b61a28a2ca26f0e1c9014a938b4a4b42255c0b1016602f45498ce50db244dc25585a12ccd06160c281830aba16949de584f83d252f40f385f9000e442ac26c4e3260d612e59a812f161546e68dc8146b08b062c6534e8fa4de0c1c6539845166533c67478cef0fce33c2747c7e31d1d6126676818d17a5611e0cc8ceea48b611c25c9244b08f335c2598cd2b08b06646585843a8c21ad29e7c61b0e2e1aba400c047082e01bc9e785e68c9f5b2c327414196ba1a645b340718c6607ec02582791001009e0a0802700e161066b487d91b310756024863303fa0752090c51b0241220e02880848d37220c34d583f8c662002c1ed60515e605a2c1dc03b262d60e62ac877c910b5b2c2f34121910a0482c1bc411010d4ae62bc92b8b06b15e43aa83052641222644481b2b067059cac383bf0f9560c61ff9292a5634ac40b448a7914e4c02c17c19516c560b63fb83c6a4cb032c932582ba512157ac14c3892b8d12f61ff84bd0929609e3a8849109260ff435c855f0b3a5432c12cd990fb2365ac11c7ab237a1ee2949c6c92525569622695a4af3b5e74a8453738f1e4dcac10c7d7157d607e2c28496a46b1d4491a581db03635b43ef8d9eb0371f5c3f28d6eb0331f5c4ec58178e9a60426c8c5ab1b21081e0e48206a37f19ac8df581582a249826c8c5af1b21604e0a885d10a265d3418d961ea51b16ec9465811a8be1b2445f889d239a23a6474955e914f229cc07c89d25f160363f5980b8ea24b0a3c0c77d0f021ebc18458098ea24b12c03c6712fe160163a89184b0071b243de58018ea21fac962526d8ff249b2bffc3d52d2d5ff63ef835f2bb55fee3f592e4aff315e43c257f78bd618dc3a4877cafeb15e492657a98b5a12ccbd4578f8b825e3abf9c36b0d921e3c3de57f18af2111abf7c49d0de55fb62e09598afd71704b428482ad371d44b4d9712835b06b40d482e6afd31f6c3ea8c8cae43183cb90503f82ba1e541ca8332900320040e94edfa07e105c76f57e795c21f5c57357e580b20a4c0f357e395d61a048cc8246afc32fe419e8be8afbf2fb41ea8bf2afbb03cc77757db9e8e03e47774bfd9e9203e477840998132038a439c8732fb62ff41a88bdaafb70d3c1ab8bdca26741ac83786fb20d902b689980acafb303cc0778ea8a8ff)) (q (ReplayFast.packedGroup 6 0x180430285f90be24b449f39555136e275e84d85af13ad4f9e2fe86010c0a17e42f8896f213616bcc2352d186ce1d343c7800f003e007400b954925a225ac25985ad121a1f5c4b852d1aa921fdc1b391132aaa0f1c1e2830713720d2466887d725a1426ea8793e692db425c4be9845125a25b4aaa89b4a12f14ccc22894d831a2742363d5392a922532299c97d0f6217f42fc891b12761b1c37687f72aaa24d4299894319e30c0cbd646c792761b1c4a185332aaa24d2299d845129e1e3c4e4814b12a616bc3eb921b1222245c463883328be5d5c4a480b10a6633c44a545338b8a113429995d48d8f272418183810d8e1aecc1689508d8f499449a836d07020c0cc22894f0d8e0e04181878f0f72432c48887f729ae24044a98951069252b449c497d924625f449f4a1189725e724bec9c9308a25f44e8818d12b925f6904897d025a425a4bec36b0f1e0c2c84b874d2fe6244c48b885b118e5b5c4e8856b0ba21ec4289815113ae587c2d787d70b820f341e797a928be2434508897d095e15e4338843ea12f27941b5878f13d61f5cbd489e32f1e552a08fd52b023d403684b909b058e4032a40d4811f8521360b1884c8a6714cc40458498fda3872c23c00f003e007400b8970b08b28a48e089c2b0171aec4735709906a246441888a30d760db4b848494afff5c540c78924affb1fac3fa8a3caf871704b0f57a78aee174428985bb02a24c3c3f5961eaebf0bd41db574d8fba1f8c51f5721a39e5422aa7c3552f2928a649f8199145249bc4e848a187aa159c45392f9027a2282514c9c92e425d7c19e8a292a9e06540c58199123a25b4b8a857712de46ac4b585b5197513ce2bb84f2aa9f062c4ba4a298c025c8418585fd0f365d342dd97a713925c84300830b0bfa5d7c3cd974d0b7e16ecaa785c10b520cf43c68355033228a450f850d197628c4bfe89e5026e53842bc8a1507fe12c4be1911901624a4abfec5c512160ffc0ca8a15125a4d5627e9354aebf5c8418585fd0c02062c4b9879b2e9a16ecbaf57c3833226d4ab689e4921704b44859242af4f066451b57958f1e1aec3dc56e5946e27b409b96e4aa270664a8957798fd24c6a047c751011d5c86b879720811f1fa4047575f833228d2b90c19913a15c5e3ca93438b9616ec0ab9342adcb1d54ad3558f8ae61d54ac7564982ae0e8aad5c5d102ba4d0aad3c5cb0aee563aa7cc2192ebd53863aa85d1026e563aa6fc07f021552067a0824f20394f363409480a79334d41a88de8a7670d141964d219c161afc69053618e0a1bf483e45dd8b7217729a9c6a72b554ce68a291e291cf0ffc1ea88e68ccb1a4c22684b50cca4f2424946658d2616d407795070cca11aa39bc62b0e6d4cbe10a95c2a653132433d86af0bd618948f286f0a227311c1c39329070e444a8dcc56523724c0267dd5c30ef91fee67d87fb2876311c1c381510b764c3c9b0854d22324cae47d8168a483614c0b4523987fe0f5422696972482124267dccfb188e0e1c995923914894cae1c38197168d4ca65a39239832e2a6a67dc3871a01311e1c39113070e2d1c1c583871a0e15ac1c39329069a48e42d7874d0fae1e2c973890d122e12bc46393ed19fe517caea8cfb19fa5e3c9338083188d4ca61c1838719e94c460a8935c988f311c91cc3871a09311e1c3838b069a4c4491c8b47188e0be4bd5531182a20df41c3838b069a33449ae92391a0e33dc968c74d0f6e244448095a919f948e668387d7222747046804cd199a2444c1c38c96a22733441618ceb192d3fde88982450bf60af2675c5d101964954a3a93c519d2167c0ad854d0aba185c2fa8643048e0aaa674c0cb24aa51d415282ad02b648e2668c987188a0b0c13a92d1309e33440e48fee99a34c443f6931106e20d8c62292d10586261c13a984f039233449ed80cd0fee33a413a8ceb0de63fda988cc4525a20b0c4c38275309e07240268ffaa5a331141a6838b06fa4c4496882f916654c460268b3719a204b4b6b885b12264b9c65a52d1871632dc1a68c45039201343a692431226216c169812d166549ce10e9353044945ce35d97baa2ab12fc35d979c9fff19b43984ff186e2576a769c91511464be2747c1f320a538ae3aa866d060a1e12678c4f1020d33763a697fc99b7473444e86bb09865b92669c573226932ee25a86930f1645cc35d8b43af7623fa458c8b127712a6606583a0952f23ac38845e18bc22a5c66c8b392382329c0ca971515192a5e2f08b392382329c54b85e115324a746694a998bc24704653804d19b61a4c5a18cf11796559c66a84b51976325c35f8a990e2223ac476889d239a240490393830a7a3314bca93db072a337265dc5e119e22f2c5a18cdb2382329c92a9265198a32ec9c188ff239a53fc66e8cf3873a3932678c5e116724704c224b438bc22ce48e08ca7152f065454645e199e22a5c2f04a99896a013405880cb2b2e325a2f0d249167601342dd929f0bc255cc5218b3d16865efc3f58b44952f33c48e085750b76177c25795730bc24a7c924804d2e2e2a5c547964915221fac54c878b0d765eec475956a99e3470446f8ca716824a7c0ca8a9499df1a4c8704ceb890e5f3c35f8cf299af1d341b89296999704dc3aa927299830e6ca884c9ba8524e52026d26f00992f562dc971297a34cac59fd15526210ed61da904a9527) (q (ReplayFast.packedGroup 6 0x4ec4b191b72a6505d62998495027627249aa8a1312da22640ba896b12c63c7c4ba86c912b64d544b4800f003e007400b8fa712c2471c4b387f71459471e3a685690b5a1f7c1ad890d0f1625ca7d3cfa72137259c0cc893482eb272409d84950a664d54509896d113206340c9894502ea251c7d3c7f706060de41e34175831a3c7c4aa9355031a25244a586c90ad20ffc0c685c512e21fdc7d3909b117e2274a388175238e28b44d551c7a39a1d348e38583115d25c60c994d291334d5444c8f1f12e206344aa8949031a3e9c84d88bf113a4734ba5955f02ee16143dc509b8ad250cca2d8a229f4f1f5c4a94971a6aa25ac4b489750b5a4be444e88bf12e2517a4b6d3550276272435c889912da25ac4b485ad25f2227445f945f2a7246dc4ba89718fae25ca4b6c18d0326251c2fe85f90fee46dc51686f69133258c363c18d128914ce24a813b1392007400b8fa70a6603844b888990d8e25b48db819128ad25b635c89c9098206444b5897312ea1f5c3c592d8913325b444c819112c625d478fc7510fd25c9a44cc89903221e2c3eb84c10bfa17c44b5896325b21b244ad974f12b21ad434c80a31e3d226626080b5213625ac4b1897325ca16b44ba87d70f16552496c86b92e9e2564ad28699014622647b489070fee4e7c4b352d98b5a113496c97bb0f6a22fc29b85d6aa9302d44b987d7213613042fe85f10d6a5524ba7c23105560deca2b55498e361c64840497192e2174c2838017003a03844e48fa7098217f42f886ad2a923e3cba7819112d61a4c4b95549816a515e0cd896692e3174c2838017003a03844e48fa7098204ec4b891b728ae02d44b5896f2a6725d44918972a8af13047be49718be217f435689f313f2258c4fb80b50d263e3a299c4951f4e25c4299543f8af210fa4b8d45712e23e9c4e48197033625444a58947124646dc4aa49719f4e25c40cb819b128d4c7e2bc8444a5bb2894a7f89e292e33e9c96e813b12e14b7600e801706fa0d149ed96b301c53e9e7d385d32a66247284bc30703d93e9e09d8fa7124d248e2d6844d0f1650fa24ad31f092a248a7d3c9310b5e272400e80171f4e246c494856b236e0df449993db068a1f5c05880e32d66425c49785d725ba22fa98fd549092a272400e8017098206440cb819b126a251c98f97ed06fa0d144a9895512724f6c3eb80b101c65acc4a886bb25ba5b5e47594fcad671fdcbda48e98e9a23a2972c7510fd24b9284dc0b52135571ea7e8938ab1f1aec3a687b4aa931254a2bc13b124e25c60cb89448d8f06444b14495aa92508c09d849512ca27c224ac9c90276508c4fb84bf0c0218142f885d30bfa17e4a87958f128a25c44fd8495113a22fca2d89f8892b0ffcae384bf0c0218142f885d30bfa17e4a87856b092a557c05885850b024b5c4ee94570d8e258aae3c6b90d7e1aec4d689fb07126122ac7d423027625140cc89ee91d31aec474541786b6505aaa7d355136d552e3268420aa3716f4a8d55458ea24b92a9cc9730fca259aa9bc9eb0fae27b2a98c751289e509c8f4552baa561f7c3f28a3eaa5728343eb8a0ea89f1d443f492c4a84717f42f895492a725fb4357531f8f2a173c1e8851302ae4c7a9f3d1bd0f554c8611492d183923f92949ca3514465ea451f509b816e256a7d3c1991f4d425e26084bf125d3e9e0cd891a988f15c4a114a998fba553a458c78d0b8a11344584a1b8bc650ec50d4a2b832a2552514c91b031e24d250ed5491295207e27b881e892312c422683ff25f2124414382811fc9280635c88a093af540c9cb8fb0938f065c502497f8736469409b979292f315e4183932092db06444b9494da412352209dd845027627440cb893e8a67065c4a9413b924625b429989db308a0c2c00785fd003a17c43f6813b049225341a49545143a09a24aec7ed079125362fe897106160074c22813b0492003c2fc801712fe4d544a695c706060c1c0f7808b127e26a44e3912d12f125361c5895d129a24fa4bfc5fd0be21ad43a887ed0b9e0f340078601003e18142fc86f1134a5b143e7838b2a3215cc2bc81270e92513c28090dd1f4e543c515413b92e21d443f685cf079a003c00f85f90be2005cb0d83892aaa542c1e283c706920c0c18389a5228604eca8c81ed290654c42b985790ef6049ca2785011d823e9c4bf49718fda55244b894270712552c1a483c492e31fb4975954b0b4a0d249ae496d9452270a4b2c3cd07a21704a9b4533b08a28a418589c90f1e14cc5028947125215ac4b6896712e227843a6836712ce28143d889c9001e17f430086050bf217c400b8965140227fc2d6909b14124d5450985ad13ae2432500c5d10a265f0a4ebc7d7141925f68758a99223125c62e88a050f1e17f430086050bf217c409b94e12b1e15e450089fd07fe12e4875911924ca0d3405889af25261b24a8796b3114227fa4b6ca290a66251cc22818d140914ce4e4800f003e007400b897d212e25b42998c4713ae4b444ad89610606535c1e3834912e21fdcaa585af12de5db44b552d1aaaa48244d54c47924a482448e49d7801e007c00e8017188e256c1c089608a6725f484b853312da4b4448e911306ce275c3fb89310fae41c24ebc97d212e14cc4b692d106ce1d342b5878f308a27242fe86010c0a17e42f889d7125d4b461b3874d0ad61e3cc2289c90bfa) (ReplayFast.packedGroup 6 0x14ce1be80cd27b50e9e3f1835f25790d66289961e84f31b241af87ba82eb47a42ae920e827705d48e0827902760d644b181750aee27244b397a512de0e9c4ba86bb0fba4d0c3c489730a6649ec8d5964b095e25ac4ac97bb11fe4e7a299c35904f204ec4b1817513925e941d3897512e625bc4b387dd123a5efc4b585bb2fda17f42f886af2a750d660ba85bb06b2270c936817486b304ec2b4853302ea0d642c186f9074e15f22c1d7fd071e15f22b4c18b128914ce29981750ad2062cb8a89508ad3063c0c5891a8a67160c0ba8577139204ec1b0927b095e1f7435d878b0f72245447894fd03162514b25893886b305d42bb813b1392003c00f801d002e0d644ee97ff13ce0e9c4f683610d761f744f5878b0f722444480818f124a592c8d5898d273e278a1d3c1750bfa17e43a887eb2e4e5fec378435982ea09e409d89c9074e14cc4fc89fb06b215dc3ec85bb031e177c88e892709f627dc8d589f1200227ca299c5770b9614ca1d3c3a702ea15a41c9980c8ad315a42c1c18b12a515a62b489da8afb062c4aa4569a9fe245447887d902ea15dc4e485bb031644742ef8951095e592c35d95c6874f26a400b85f903de007413c80e906b20eac0ba85770b9627242fe80bd074e0e7c1248f6f1eea09ec7c586f70a671d44a8c43a7939202f41ac83ab02ea5c5c00b801d04f203a41d38f7a892b1fdc1e2417582ea274213cc1750a66253c0ba82790a6624b40ca84948a67125413c85330ad215f437c8a2b0fd65c4cb4d8591073a54ba2bec5690aee5ff49874569af4e14cc2bb94e1139215a42be819512a515f63ee86bb09865efc2be819512860d6cbf68cdb2dae24e22bec195129515a62dd911d032a2542299c57729c204ec4e48927124a24c40ae9801126614ccbd2892e8a6753fc48a88f10fc61aec299892b0b765fb42ef8921095e53f2299c5b50fc649a465d449584f212548e085328a871f54bdf4533af4a15dca70813b139224a44f789e11412130c5069343261e1e243ca87d3141e563c35d891511e253f465397ed0cca27fa24ac175140a05d409d89f5236e28dc1be815d04f2272400e80170306038c29984950d76150a299c13b02ea27d41be91b70bfa17e42c186ec892b0df40ae818301620e348db8a37125a12544cf85330a8728c41a296b28a6717f430086050bf217c4261950f2e9623aca7e8a34892b17e400b9737212e56da13cc17504f2274409d8577235612542998543141e60044f745438be217f42bb91ab2e2a1ab409d89c9079a17e43f987f913f61bb451e8a3f2776286c92a8fe30d26434a299ca250fe627fa24ac57729c246acb8a813b139217f42fc87b10dda12544ff8a21144627cc4f1837d0ff21aec3ea925521960dc44d944958aee53848e097a726864a7c93d89e124aa1e244fe84af280626ba13cc1750276272413c849508ba14cc2bb971529c25e9c9a1964b253e49ec98792550f12269425787d30a865eec475956b1a9226dca018a168a871aec8084533939204ec0ba8279092a1ec42fe85f913ea0e3492a89e5136a1bdc3a6835b0d9211743d883ab0bfa17c451a87d90f164a5c50a935514621ab43fe8cee892b12544fa9423143d12563d885772e2a46aca7089f31442288cba692dd122a23c42dd86bb2356177c25794fd2c96265213cc17504f2125451b929d144912560ba813b0ff627d45ea89f284f305d409d82790ff65e9c4fa427988ba05d409d89c90bfa17e42f88017146e27ecb729715058628f4376925503de12d4ba68a3f0d5a26ec7f1869306ae438486c95972026431c2ec82792b560ca48214175892a14cc0ba85430afa15a43fd86c703322552363c56902ba272422685d30bfa180430285f90be21b1c3fd8a3d141e543c1be9475030625544dd80b10ad651bc970942e8ff74954a9846c7a89e283c1be85838fee4fc22b4c13b001e005c4fd89450b0627bc1c587ed1c3a0f1c0c293e106060c1c065822f12f626b4a13935513e2022c8964543892a14cc0ba857d0276150c2b48583833225122b4c9c9027615a425989ef0b06550496c45838ba2144c2fc86b90d761b244fb89ad0ff61fdc06593c5130a0ab42ae83071e4515a63eb89f88a871ec424a853302ea15f44e485430b0615a41c695368b071f5c3649255137115a616187d70bfa17e43e987b1002e495437b81ef137254ac1be900f13020c1c1e34543896616b4226895b12da1d34aec874d12b61b1c25985ad0b8a1aec2a1856b025a175c48688bf0b0622bc1ff92551131150e4ad86c712e215a41ff84b30b5a17142eb890d117e230c2c1889d28e2150c058812925660e4449d497192a24d544a4496d8d8e0e3492a89aa92b70d3436384b30b5a49549ed893b016215ac2eb88bf113a5d2ca3886bb1133553c4d846c7896616b436492d90f161b1caed9811069a0dc49ed80b12e9622fc50c95d50af215aca7089428d8f12cc2d685370a7a175c97092068afb04ec4e489f30d8e0e3492a89e32a6226cc51286c906e21d3444c857d0f76245c46385d70ad6252a44cc7d714451b1e4e484bf14264d54510457d8ba615f42d7929282eb12540ba88990d8e06344a546c7892a05d444c813b0d8e12540ba895b113246dc4b8495b9132256c0c6895092c30dec905495b9132256c0c6895492b72724491951c913325ac84d896f1392))))) (q (q (q (ReplayFast.packedGroup 6 0x2236446842294371f8450d426b84d63c9c0264a3d8526040a515c7910f26477c9fe4a21a89228845f34a1fa15a287c8494a25835206ac1534a238f221e4c8ed93fc94430d941b48cf4943f0c4c8184a1b899644049dc49ffad3e27fa50cd6930d59285e59f82f08c3b15cc30e499f879e04ec360899f0db212b230ec61d0e8e1df230ec61f0c3a4782509cd5b06a2340a459c60b0cee194445986ca941f09a49cd804c941b18ac8f749ffa29618acba249fd807a070a4fdc62727fd27e6b4884c893ef3b940fe905e93eb04dc065818693e70a5cbad451383561454289868123e927c60f580110de927be24e871f1c3127b616c829d297927ae321829f03dd279e10594b093cb085c0e149e38c561e0a4f0c03b2d5d194e30881f70c66194a4eec4110119276e30d87230ce5272631b85150a26186c99649bb84d231124dcc67b0de126de2cf858d02d10c064328300936b066459942838b3e16340b641cf80960a0c0e749b38b8212024d8c9b113663cc412a8f3e9367097c12b901a93633d1c811825320c126beb3f9054935b4504b4f91e093571af4a8349a98bd617b437749a58a2256fa4cfc017003a037a4cac565243926362e092f2930326047b190d108ca435224fc5cd0a9e127c2d34981930243742318f68930311842338f6692f7025c06f4975a1ea0e7a0d1c67904f6068a422c67904f6024c0d1d491108a068a4b9c3292a5101be01280fb00dd18e63ac863892e33cf47df824f203125be4b790850e0e42224b7c6fd0e02420a4b6c15d2649139e27392a092d71574791403190e6342a002c03100091fee01694d481ff03fc3fd4185871606124b3c56f2f31256e3ae97ca92b301e4ae549518fee549a421c965108521c628b8870907b007441e43e18c320f824a5c26322bd251633d93ce8143086c050494380725d0249dc2992e3d24cea9a813a92633c4409d44a18b36128222dc039265d027604e845a8d17027434543ef8b7a0fba497d52302751b06a92813a81731b0405c492b8b8e5ae2448c56d11212396343962e8a73171429c48cfa64e5b12443c7e329f921feb0c961290e3154cac0483f8b624a5241ec01b22711fce3eb96cc8f67020ca06478986c2532a1f0c03507c11c9e55e819716c912f63da9213097919d62f585f70ea6197c30ac89b0e9115f63cb92e887e317042df83fa86ef0e8488983a8863f0a84a444117863e045c57c42c19faa07f47d541b78b7a0fc2051c0a3069207c425b8349036e0ee42ec8241048e1a1c34086750bf617b4674827512425d441df80a303561c9c2be83bf001e0ee490c802303e20b040fa83770c2a1e247a68fa31dea097401d808d10fe41e4208883f08ce221a3c4c377009a09747548f411e92023405087b30dfa10ec39685e51e8617547334377a1163bbc7a3908920da02343d9843b0e5a4d8483e80fd16090b0613a93d502e60eac7e18fcd1f963f4431a86fd0f661b2c472887106ee0b0c16582c11f791c9e01181f11d8200ec04684110afa1c9c7e18fc91e4a3f347e58fc51fa2233c305846710791c9e0fb90831e8a24bc843457d9f523fec7fa892f1e5906de05181f1069224ac49281b7050e15f4120801100121e222bec38719d10a1e065975a836f24ac0518925302a0d2414383bb0bb2248412082470d021a1c15680dd0e4e26740db8fa91fd63e547fa8f2d027e09742be41b7836e1fca393c7270ff2141a3f9cfbf1f263c947e5813f01fa1194527457d88ca2cea0dbc023124a07c40fa81f31dc6415479e803b011a185412e904f082210ec0db958927a50a1e49281f1078e444c1c3857d2bae5d6c12087f3050e067c026977d1de924be12e804c9257028c0f88349096d249e49390f71fd6249e4938ee303fa414a493c1fb03f23bb2492c927124a3efc0fd8fc8924f3ea47f582011fe524960fb8e8e924306ac9ea85d929ca090400b80d7221506062e885a70aa60602457c5fb0bda1d2244cd43914a62eac2678b9e8bb306ac004801d012e442a25bc1bf037a17b40048246836b5d6c120815b0305028e44c81b527aa176404b83492eb6035ca7283070146087c01c822281470d2457581b50bb2025cba88899115e2bacbad80dd0196025cba88307078e1f4c2e8866d199619c43f6815121d6154c2d385a90b8212dc0518d831a8235fc6b88d811b0a354c3c683670e9a3f6a051c509014632d46588cb71966248c65640a39e86028c5578abb157e5ebc559469b8c261a6c1f048af8ba2054487585bb0aa6169a44cd1c10692176404b82470d0206d4bad975128ee2bac44c87f701ba032c2e8872d0e52054487585530b4e19ac2e0850291330d242ec8097048e1a042f681b52eb60374ba880cb28ee2bac62285d102a243ac2a9855d037e169c3e885c10a0e22644578c8918b922be7a18fc704ba41f244cca79150629ec53f8a7d12462a023fdc0f91e8517667e781b58692444c1c383bb2bae090cbad8241288217b400481b522861fca0dac1b5050f176412e8f2d1e920a1c78b45d99fea42241438f7e836b01342ec908b0c2a3e8c8468f85006206d22ecc5d91f2d1fce7d48fcd050e3daa3c4c10729ba040a363ca8314fa1f5c54045d98062405479794d51ee5160e14d948c8afb18dc34381ab05320e2c37a86f72352002400e815b01a61c74a05817e8ad3054401e93d52305) (ReplayFast.packedGroup 6 0x15340bf45658aca12c491c546fa39a1eda981c13b27f517162e29302a8bf0f5482d545b8ea61d3c9a9545798a6490c62a4a118d922842a24c4fd087d23f6335857911f950e6182931aa8670d7c1aa8d12a84f0d7c3648279303e51ca95ad427256950a658387e51601509e3ec87df1b854ad66e387e51b890566081910300fa4fdc944815887cb4ffc23f848107ca4ad254bc4c30d76336c54b542389b64a0247bc55f11ee5e8268ac3551a2946ce8d9975ea81b0e5cbc04e67a93a52943f287d91ccd502e3379658a807193421153ff8d56523a20dc3ff0962106a9f9cf411e920a1479652598b72136c92c4081810208829f8c245001207029f0c2652bad125e2a5854d092d47ae7bc91eb20354f4e3e787cd0aba5e4a19bc39502ba0cda808c6f50b0640429e8c0b72e91267e1e8899e892f125c3e5492d925a066448d470b8e1641729b0c5f726c1477e375813b23bd4f3e8f792eaa78b1cfc9fa53bbaeba351a9bcc5790ef94d862fd86f0a263033489849ad897626b29a1c6bf2abd4cee6a487e70fc6370a99bc4cb0e21458e98a80d90041392e38888eb11da2274480916309250f6627595ba87af231c76e40b981760f641eb80b89a5f46f499a4d2d880e1bda331c6a70cc61cc2692cd2f1a5a392c35e8d249a5f34bc7304d2d8d921aec696532f8ea24cea996c03904d14c9e3a89325a8c2542a987c0cf15d60aaa7f8c74d1fe13dbeacf85069447052c3c7836d1edd1d5e5118756a6171aec25e52f9ae724baa974c3030fda5a1a972c5910b4211f2970c0090491469627b86a9103e518c398439b8736288c8d24cf18fee33c2896d12d12494b763ed90f093c718844f152d7903e452cb4c52d5895a04ea4d0c9a10efd4af6351823504dd4ace3a887d0a5430c1c1e05297aeca40fa7b4c7951ed13cbe3368f2e9ed305742e88395258a3da487d4ed1853a454a0fbc1f71da14a5613982692d2657b2949c09d12e549b635c980ea4d30b7c59f4581a5aa160496b52578d761e2c2da8693089a5eec44a88ff2cd149461b69794935b15b4035954a9113222472b86bf1a71222635e94c28a6302742d3449fa85226b4ae185308133016c2a785a7093e02621f0c88907c10426084810500725d82084c1a7021126ee9cd89baa48b249449392318072456a90ec0392de90bd617a8b5482134fdc08452138fbe1f946cf520fad423832905cc850fae31fa903c0cd23eb13ac08351e98b260cd27a5cf4b20c909368108fc7049a41728edc52b01d1405e62494809e773cec80b51c7a97a52bc0815189809218cc9e8480180562002829c3d120a545fe2c78593013d457e36b86d501d14576106863d2d2944b67e8912d298e415c0f98ffaa2733f44896cef503fe415a882d06726f23f4287ac3cf07a2129409d4fa5a0963cf412f9054987b0f3c1e8813b09d643d2608cfa5180630441b38c3ca20308541e450f5a1ea129287bc549307143d6a3b86dd0d16129a879c097020d438e0458102a1c31cb4a3b8106932b16c44ca50d983561b4437a4ce5a48a339466f84c519a943567f6824d1fc9414e1e7905302753ede7db90668da31b7409d86d0a1a71714b1c41fd9d523cb40fe8f449ce33a2c73882531cfd431e37b8728a127424cae950ad99d22f6284dcc5d031a2eda15bc2b705e1425e0de90938072040a829c4eb094d413e01c95d2a0874bc48854f9ba4ca33ac065967a9dbb1f6ca174ebb9d7604f409f8edc9d773aec0a18f9aa0270904bad9011813605fa807c36706e62fa2800c03929a24e543bf4ff38072082c0de4fe391b617bcb0241c5848609042f681c49fbb574c4d74f3199364782574cfdd1f960b9c5748f309fbb1d543bf878515d21534bdc4f318eaa48c41774f259fa240941278f4c90e719ec38b918884a321cc128825d2fa5094679282511e6133d67ee8cf706ce33d27eec36b06e234ea7ead05504ba3cf27e5c20d22793f2601c81bc9f8b0aec15c85fb0032091a7dec30704493ee63a897f89f57135c38a4fa7ae424cd2452c0d311493e5e2b19372990f5a7ca7c877e86670cb48bf833294f3321c53f84cb14f1321e26b84cd190d31e601e96050bde4562631c4d726c9312e3a887ca9893318c6248c4b06ce3142631cc6306d60d8c6394c6398c60dc463c4f958fc232527c9c5a10f8a12b27c5c5bd0ae647827bac5770bbd3dce2de930a9edf129425386b9016243cc3de4f6b819a3f3a7aed24b1e6b05449284da186b65cd2439cfcb2046093c7a34321864257ea018c873006236841b1836f181136866d08bfe9e533d7479a8fb904ae3ca279ac25d04a23cd27aecf5d1fba093c81b4f698aa24cda7b3c5790ea21fa492b4f638aa244148fc4f2f8fee4c6c4d087849e4f0c1c3d7877e9e473ec48a891869e231a4c3f187a692db0e544b6469f8df61a7a747c613005e0f7a720c09701c5203618491ba8153184410190e280df02a4406806e8347024c0fa824f034534c672087d91c7d342e2e785cd0de533beb99877c97ab2f5468d8d310fc634ca49dc1ab127653aa3e3c5c124b110d62b9855e812b18dc33d86ef0f8e1f14a49861f086a322404a88cd28d510d630f84350abe15cc1fc9651219a05ec4664ce9831a2d1a665c2db0abd322602b915c888315e42204bd5ae1a1f943f38d36975704ec37893f30dd928fe313826711b5)) (q (ReplayFast.packedGroup 6 0x324497595b10b2216943c882bb02d627fc82396a720ca0694399824b0f3a1a72648c6fd1c8a1f5c6488e429c8b32447224e5fa296416c71e8c9188ce3cfa645d5272eb93206bae90630dfa1884a938c810ee21decb079065226a452c7cf879d2a82397a640c3c92eb928ee6408c8b0fca3242518ca0914761f94518472d82660bb228dc46708ca416cb83905c89335b2c39497850e5219b4b65872d20c2418c33b90670dfa5c1c82d84990c421dc4b0790651f3e3cfc3ce851a89335e941e4872d0e525c1c82d8e8720c2069c79f973508ce34c4bcf92eb1c3a17f41e892d50b22126409d4d319a625d2ab94c2170791512ea118549289502be020848281572054001c0ab000602ba8abc0e12e52455abc6d78d25d5398672f8e590fae3982582cb0516061f5c57e578d8b4a4d72b40c6151c2d4ff631085c12a76069c97593cf0cbe5a020efc7950f2647bc9fe81df03b60e7abc2c66d2f03452cbf556818b821684b405777a4b6520abb9d25b0109324e6488c9319155db697587510f225bde3c2877f0ae65bda1ccc3992a215d962a4854b26671924999566b812e59aabaece172e9f6184975574dac1e58a26f8d5fd1be134c669887e50fbe391aba5cdff1c021f5c6fd57458ae616fc24f574193fa059a644c097052e322234dd60f02cd146e233802f0a361a6ab9ac26f1362013224cc5cd052e12644b9976aae67054c09346158efe4bac3a887910c295ca602b80e0ae4315243be54b3a966347a649c7d719255ae631e877b2d715c7e5718dfd099a5d1c70a56cbae1a419a329c2910789141620885048c33083c1e443df8c3200d41ef96cb0ca54b561e792d487ef10441fb566b852659aab8dc46120b55c5e07580deae1b096c139804cae13026c9ae4885849606f213ec88504f906c614f8baa814b06c440b402980520294054570788624502170c2e10abd5bfe1259106adcb189c34082630d6902b601780ad07bd5b3601e8166ad8f092cae956858b1e5a12a3fc60b08ce51fab5fc24b09915ae63b38616ad5316fca0c56a196c60bdc6a3569bad4e059ab48cdfb1c1a0f546f856878bda583a94cc4fd253142ee3c795be9ca75ddc85d46898d125daa71bc0cb020d388e7118e29098e38da69ac1951575349e69a86bd1a4d34d672986bf1a6952de6f48dc506c634d205bc0b7296e02cc05e8ade816f299460d80b717bd2e7e5cf96a9173159fe1c483c4acf71a048b79199049122c60a588b0a64b1d44bb99324ac972e240c48adca83716d4b744ddd98321a4c6114ced99da38041a98ddc99db0d841b68dc899c33384732941b1c7d3386b258ced0d263382b34cfb108ea1aca8cac5ef232959762ec95f8a1a71e3c869891124a14366a9482ec944f4364343809b144d592e34a86991c7958f601b9676ac735a4c9084d278d76349a89dc24b227558be073938aac3f0dc49734ba1ac3e2ec434c8ba0ac3f1a5434b8ba29c37386c34a86971bfd386e70d86991bf958666f983d51bf944ee12d939b2d2644ea703c06700ca31ea68ecd1d0d7a1aec68c4d1d9c0e1b2468e5613adfe372aafdc91310b62372aedc7f71c5542761b8909cabb31ab47dd55cbab8e340c35d8cfeab8f1af43648d88ab7f12ec2c0c56d0e9a1602addc36b2949495e25a92568b031aec1ff8580ab571b24b945415870e4edc06e9414ab4b34f41b38d4eab3f1fdc1e1546f8a6e51bc47f5597af1a436aac5c6931711562612e908aab03106482e5279819e303a424d4b102091b2e772905d082a416a33cc13b019a414c4994635816249e20e9c679009218d413d81d310921b2aaafd31704e5553e288916d2b16157aa99c0092a65552e429885c855f1ae411382aeaa930d7c1aa8bdcaa83146c82d553d8c4e51aaa99c45325e54e960c78b0ea3c315bc2db91e11e46450430f8220a5b312d4a9950f989664b6265dc5b51975399e35490f88d3f182c34f4ceb870e33aa4b5c55312d5385e7338e16a65f27cc9d243378f2a0cda747c7ed265d02a601480a893eb119c7474397872e27d241ec0592e351656008883c8943165425055398da61b3436c813b0c0d26464c8877eaa6f173cc1354178fba505aa9ac5f72f6d54ce3f1978491d31f6c47455318f1e5c2265dc7d9197543e62c890f8a46b1fa491a552f868e5f02a19c61b2f8933ae9328ceaa79350cc9e455298b964924b318b3e9bdb062c6214d159a2a34e41a88dec82c305842299204aa4b062c5f649d7a20e275a769c39d145509e63648ed304f1541e24d855ea553113495442d38e9a1e3c42b8867239a0b4c18b95070f794f4e1ce86db01964f4aa91d1ef0fa1547690b9610a4330f3c1e892d4945728ac90c5507838e089cb5f4f11ac7a3c42a75c4d32d8d5386391810aa9bb001c20754d5827613ac87a47478ae61d1c330877ca7ff13dcb2e52a989624aa264dc5bd2e0e4ffc64d5491a9225a843ec8e5aa9a70a5437b54c1a98234da9e8c6c927a1532e3f387e51605443688697a2a5471d4c8fc910d25453d8e7b191110c82157aa09c35528265e5268ac35f1a29530e92f8e50a94b1b247699472a93b1444b499146a9235a8472e548fa91e1f9c3f28e42a91f38f43f18e3ea91b129c09d53378d264cdaa44c7e31b2d315669d8cf703923152a38c6a32a7948e617b8d4ca423451435745e589fe032c90885930bca) (q (ReplayFast.packedGroup 6 0x193c4fa445b804e069483386db2e1a418422d851b1e7e5e04236451ba0c2417c30586f90a1709d40f897c52e6911964008ee488b75c34830871d0cda5c7c82e914b2e35009e83381a52e1a4184013845b08ca1d448db850b20be1c1c28d8f3f2e6a160c37a8f790022002467d85792906040c366451ba0be1d440f8830712f2412c3bf83c30f0a0e2c1c285731a9244fc39b905b208e0b1c7f6820b045e3b947bc84171002348c0598c288a17119422d9067034a5c34a9397b52e6911960139067034a5c344d4869b2a4e116e0139067034a5c348308e170ea2116c285905f0e0e3cfcb9a8687085e170428d857908ca59b441391152b8a165228dc77d2d3e16548a7442f885e146a285d067034a5c340138e170ea2142a230c6df2632543c518445ba0ce0694b8680271c2e1d44830826b03e23cfcb9a86870a16417c383860b1462118422e85c108b603acb368827222a092c31780030ca2235440b445ba0be1a1c79f81f10ea23a2c23284110af2179c3c2877d11ae116c31588111dca5e74b9f88b31ef111962e096cf227e15cc883877d0a4e1652230d05f0c161c1c0f8846101d6146c233846520b641748a094790822497c7729117004a46247f6451ba91e37f2230d05f0e0e1d442308ae3082215e42f387850efa235c22d862b10223b9496f973f01f601041f88f7919224172285d7351e7e4184745826b0c6e188488a850b0a36523c6fe8dff0fc237ea285c5c12a765e72230c4610a161c2a230d1410a16416c230905c804f419c0d2970d20c254ac82f80270da646dc4a88f3f2e6a160c37a8f7900220024af290e30d991b4e013952b0e62417c83381a52e1a41843698f3f2e6a1a1c3998dcf1ef21b3472f84e30ded1b368a5808d20b61b3477246d392a2009a366c09101da51fa013d0672e1a1b34bc086cd20ce0694a9597351e7e009c369873120be5c34830878701d613f4ad8914b2e8a3de482d80910796119c017947f014e3b9440994b100723fb40b381a100961ffc08681268f0f069436c875120c2417c3058f390f3a10447b395e51ef2453c02080910496416c23380ac8d9b419c0d2952b2e6a009cb868e4503e2419c0d2952b2e6a3cfc01386d30db2418482f860b0df25c3436680eb2816322c8a08f7920b60244233802f1002029c772881713ce23547f686330ca11b3683381a52a565cd479f80270ea21b64366970d11663ce47bc8f672376024422d97d3116d009eb9a8f3f0e625c34830802708da13749f4446d9a6210be233914b20b5009eb9a86871e7e418482f860b0e621be4b868e871d1607c401385c109ba13bc37b85eb0bee18bc31f865111a62204217846d227e289c2b98157220e48bc73389a4885f3cfc82f906120b65c8cb7b8ee4804f07c4830905f0c161cc437c8d3108ce416c8a09479085e1044b2c84e3004e3b948b68fed004a3de40769188808b57f471740278df207c482f84110bce235c40898350c86082c10481ef1dca412c98d92b9008a1e1c0138f9eae3f5e146984461ae3e1184a4757d583ea3b92be9c0ed1dc95f2e8258fed058e411a45bd06120be182c833826b034a3ce420897d520b618b497185bf116d5f1614a829b1fda3de4be1c04b307d5f0607a8f78a5c3570c970826e84d7069c0d5826aaf7f1dbc2af57b78dd604ec0d582990e955ed68db8687049200240e157ad8022002404551ad8e8a46b2bd3c2372511209e2e785c10d16090c1228483104e1e540ab80090c5a26941fc5719ae32195abd1c5f70c7e5fda966c62d25995e762e0844f0dca4c648f785152f395e862fb97f6adef0854b7b4ae395fa532c571579daa821f2abccc38f0b055e4e1bf85828c1f183cc1f575daa4e385a722c6db0b8239143459107090539160d386d902761b4c36d85cf0b8239129f4c6870dee17ac9f8960f0b2b16549f48248ae97441cbf556cb8cea1dfa555caab15521f5c55255e5ab863d9aad8c6d90ea21b6c2e78583012e059cc04941901d21634b8c4c8b8d0e322a911cabb0fca2afa72fc5791cbe010491147338d0e0f1427587330d35550614c88e592e62392a95d0672e1a19b4330869aa44715e4bba80391cbd45b6343829b1c82488c37b81352bca174431f916d25c5534e6f883d5241d488e14d9222a8a3378c60d53fd88b61df29e3c5d13055397eae1922e946f4a2488c4a35aa5628dc51a87d91cbd0206110808100f6195c03a8187a512061a949cc7f03222eea832d7e715c93da69ed80749cbf54ac5024e45837654e48f785152fda23926e7d223277a160a648d2231ed2160a645c13b0b9e069c2c19477012e059ca0c98090376163407492172e3122de36c813b0da61b6c2e7953923de1d5c28a88b69903256c2424bd18db204ec36986cd0b9e54e490b91ef0a2a2f4245bd29311c922ce09d81a728ee4f1c3cec0e5258a160a399c2990df91a7634e97348dfb17ac37b469f85460f1234ec299078919de10f86432ed11266343864329a506960d29543034a126483396cb2f02549c2e0845d20c2418c37e81a71462385c3d892eb0ea25c9c2d087930f2219dc9fe89ff0efa15e42b9913f090519de33b86fd03e21ebc82f860b0c62194445988d304ea22dc34f945104965ce480d82291bca1f946e741a5a0ce5b2c24c91c520c2418c37e975d1902417c64583c90606452c82d83cb1cbe) (ReplayFast.packedGroup 6 0x1c8c82e852f108a1aa47d78d3120b6118c79f499f820e059c0278f32908b009c340861b0d6a1c8c87a81ab1023041c9ae804f24d514be335866d011909ee297827b060e087213dc27b192a234a297ce1704f73254013866d0e46483c08586c683a70f143409287012e205a06aca0f03a6035488092de83a709ec3d8852f03a509ee13d80d50a5e27dcae888d28a5f0354a939741141d09fe58387db15fd09ee06a8027141e189c0d3952d04f63874975961b0716164433e8791133e181cbcf922e84f7009c50780d50a5e092c13d89f71fda406c8318ee5108a3cfa13dc02729c20354a96827f13ee43ec13d8c4c8a5f54b4a1e427f804e283c06a952d0c4e1c8c90786c71a5a583c3b8877b229614bcabf8ab881ab009c507862701aa09fc70b904729f21e1e3a8851b042a185228dc0391f2909fe50780d50072009c31381a704fe1d4428d94d52f3e5d943c3821519f5146e97585a1007230a410c82150f0e3ee496392d484ff283c06a8027267609fc08094f90e5d09fe0278a350072069c13f8331042a146ca2d91bb258d146e01c804f04fe085440843318072189c0d381c12906516c67d427f8cda19ac04440d5804e283c06a86271c2e4bac2d2875126ba542a06ad74f02ce09fc99d8a35141e009c98c89f7266646a40dc8223060a069c06a827b0c5e031cb6080cb28ba04541d1985f066109fe153827f0c5d035606a827b0c5d035699d80272352283c0d38a3528b64c644fb933303721aa411183050e5e189c13a82a70a36140cb9e849b01ba0354010945d0c920e8c08a910e8a37009c8d48a0f034e28d4a2d931913ee4ccc37c851aa6770b34154862ea353009c8d48a0ea667189c327974d25d548bebb289ff245d4c660138a0f0c4e069c33687230cd6196487a93cf008a50f435491410d9527de4fb8feca5fb416c231905ca5f3418c380905e83a73fb480d90631dca417c4fb870103a54b7e50792cd804e4ae6313869a9a5b34b47f6520f9dca3cfc07d905ca4171a848e1d21730c21f228d4c62711b6059a8cbd21726650ba62bc82e8a3232a8455287e515511c1682e870520c54626183821e960f2c1c3f08afea2db5c843245117ae0a2bf287dc2a704ea444c52050e38c465e5a855c167006e5dca825c197160d2bfe5808afd0faa2bfa823c04f299a0b345ea4767a05e32547458e871fda3f043b38d2284f73fb480d827b20c540be7f6945520bd325664a8feca0571f8c57f500b95c21f845724c8f8c42323ca6d5007a0be412c1028ee49ffb3f04772820320bd12162428379288d084610883c89fcf0de40f748019dca3de482d880120bd3f4e82d841720bd3b167628ee49f5b5e641174c8f8c7a45ec02f8c8e9f3f45eca6d80112e56385a517ca2f23513e56a418cfa9e73444c52f43e19f820f8482d421b84360f22781d2870789373e6e78ee49d8b5f0482e4e678baa42da722c08b11f3014447c4e318cd602326f8c0392b85373e07c8f3e9b67411c16590588ecf1d9c3bd8883085a0232696cee503f2412a691c1f320953256bea8fc0902f205c78c80f31d55324e0cf86f4946700e43a88a3319f5322e0df81bd0bda4d8a628c5730af244fa627c59325f930a601c95e50119234e6458c9291a3234c4684a3b985228ea626cc4d189e1f5c6284c918af25fc48e18d2c991f01748cb4c8bafd23e546474c39a67636cc6d84a03a832280a614cc290fc61f9c6464c2998fe1f846414bb38b8259b2517c643289a28bc0f549f1a36e22f4b62864313e128e63c28a338af20232517c011071e1bd2506d1a7283119a63a88d0b0d0e06ac31b86692f3a1bc2503c5c12fda280e84886f48e0f1d4438349f5987229540c88b1e93cf5b645d94979adbe365246bd5210e9123569e3919091a7234c3f187e71465234e50187e11415215646988551ff9234e46981f51f5a3f4a469cec503e63bda468ca39145e1f9450348b980b2390245bce1d0c9d22ce95b9806808b01146f8427d882e09f23c3c1a70f0d22062e880749083210485884191dfd210620984151e0502a6308863301523aaa413c5d514f9193e327920b0fca1f64647481781de03e475a481383d2079c2f58007038120463bf939702cd1ffec30963e8f9b524490747878ea24bac3bf92b70c922832328c8bd03ce07a411c97270bd6514a318c6310151184631986110ca22104a3e47339e3e1a24975470b83ce07a400894e88e0f1f24b9397388dc343ecb9c87cc8dbf3c7c97c46d3934607ba022d5fd008a1f6471840a98c22080ca7380a88d9b28dc03a469d8eaa0b643c2464f991a32543ef8c828c5f52cca5a8d330fbe34e221ac511086909fe317827f201609dc817462fa05642ac13d90068bcf201c2e795110f9e152cb01427f850a09fc7f3450b895a4c7c281446da9a60f54a48445b8816140a217c299145509ae13a82951fda5154be141a58ade127a013c26b004e419c34e81a484d7116c0139067034a5c34830826b08da417c3838e170ea21b9c37586e10a163cfcb9a842f053217043e592cd1755142e82f90610c161c1c285451b83e2417c20885790bce1e144688209042a45347f688b91dc911b622d802720ce0694b8686211c2e5edcb9a445b804e419c0d2970d20c21be436d845b2a56417c398851b0c163cfcb9a8733052a0a6c7f68f790c66452c366905b0822)))) (q (q (ReplayFast.packedGroup 6 0x1bb4250d0ff0d590cc60408e1682134ae48174081810225440844329842a042a054c0a91e7d042601383310d520204050871b0e2e0424306810b0c225dbc08583c50546526c02784a1004e160c9e18327065203a4251810b134a267c4f0943e8c1b009c050833102121a9c040871b0e2e5dbc22d86c7241e1834308d21d141d1836027829b0b064ef406f445ba05e27dc1efc03922b1042601383310d4e028438d871715fe0f7c13191590012002c01c810913ee205c36343df804e0cc412580a10e2e1c12198c0270662413c04083df08b509ae7ac939b1e9618341358f7888b7009c050871b009a4e6ca3b81070142009c026939b0662020433d819f1e050f7e01380a10e2e4622198c0812a5a009c050867b0662189c35a871b0e2e483c4fb96770d8d0cc601380a10e2e27dc026871b04424e6c9079477020a1b1a175cc5f18c21f5c62e4081804e028438d871701020bac1ef86a70d5228d4698845b009e18440d3833128b608548dd947b08c51846040802701420bac1ef845b009e1aa469884a1146a1a9c125871b0e2e1be433d902f0c9e09a4afb809728b61b3403e808327ee4524c1d80450a2e18442368573160e4f1c8af86068c233d548048fd90c2242c2366c04f1a6228d40138e4128ce181c58389e108c5116e3548d310e361c5c33d89f71922193c110914108c50f7e0408027014251dc1ef42eb810202c401380a10e361c5c151829b0dba04ec36686a70d5234c436a8063009e1b5c0d3803906621b44a2d8215160e1e148dd877f07f61f342a68045258e1cdc22d856505d6032c1968da728a11b5e04080a10536283a36ac0270d9a1aa469886a701421b7409d871b0e2e27dc3278221037250ac368945b160e0fec23146cd8142020414d802707bf0f7c8278a0e87bf0284013871b241e042c1ef4463a5fa3cfa22dd0a71ea6118c8524081804e028438d87170cf62bfc04081a70c4e1b3413186a9059a34c48fc862f0da22c1c971845b0af246ec9fe84428d9b009c040904f0142009c040867b0c4e1ad440b935107bf488c8324081804e028438d8aff0e2e2b8410f8221010218bc16681ab07be1a9c354945b0dae041c36a86cc8daf34c401380a10e361c5c33d86f70c0e2c1c3e689e120b60f540228579080a50da36ac58b14051b3601386a90daa027432085f703561c6c57f945b0d4e1b3428885bf086a289cb298051046e23d2366d7a30af259940b343df804e028438d8107004e0284040862f059a1b3422e8717009a3d6433d824515c2088437c87671fda3f04208857921fe0f7c37b905b07c65e8a040cae1004e028438b871b15fe088436b8a0f03560a6447986a90466516c9a98d31160e278422d80830101116e22d804491e702845078299004e1c6c083802700ea4f6cb2e46cd804e028438d867b1a621ad4312862311e61b32583c5730e8a1df2580c1512c912bfe1e783d129192b8605080270e2e40bc3274a7781aa2116004971c81435d3c05047338e660a5c70e482b8d0206ac90b94352e4e5832408c723020d03568e893412bf102a67bc80f120b9028601380d5014202a44a541d39b663fb2050c1d301424624050902f0152234a0e9c0a91c2d057688b970515c21f7458040a9804e035405080a902ba1cbc27b96e482bb028439780d5004e02a413186270d021ad426e847704c6189cb8e88db000e00248e895f903a603840ae816e83a70ab4193816e8153028401380d501521a94354804d0e5e13dc27784dd08de11dc73b8e8703a6088409d8681035647e43b391d12bf225cc156948b02ba4814abb855b0c911d9e008934e83a7009c05486a901421cbc27784f7205e035432786c7011a074a054c0a904960284382c6f904f73cfc8178fed1f82184482f40a9814202a410f872f004e035434086b50c4a188c13d84fd060e34c4366c0452a8e116e236905a84f7009c06a86810d6a188c2f885ef014202a411081ab28723c9c34086b50c4618942f885ef035609ec04b91d12bf20a5c0b3941921ca469a13dc1672a8e00dc9c886cc81530284817872f0df203540d580270c9e116c13d94d509fa516c05495ad0a5f00dc799946924b6004c02a84350b32460a054c0a1049602a213dc02708b61a9c06a824b01421cbc37c8681035602a4a8b808d28b615e413d877d0c0e1d1485540a9a05e3fb47e080a920bd116e050902f0c9e009c06a86810d6a189431183c502ce551c9c8928684f71924215845a843729dc54187df14f9028606a80270142086c70b97291da9086e013866d1da9028613d852f0436028232cc7d51b310286415802704f614bc57f80a108ea0f243b88f8b064b56b4c2b935c8143028401380d504f60c9457f81ab0c36196440840a184f60c9457f80a108760232050c8d30e0a21143b380a10ee200dc01d81b72afe398257fc02701aa0c9430d95ec90570c94013861b22c2035232cc5f90276525433943258a5e09ec10d8324805b3f0497e8f7920b600b40d993a12e850c9606a81ab004e1a0439190f50c3614bc4158aff0cb2181c8fc83c90ee20f1408396ab224e0ca4192873c95ff38c413d48459fda348c7e0482b8a5e09ec10d80270e4614bc06a882b21e61a04781482b804e20ac297827b01aa17048ea8681033e023494391d1292a522c156482b804e186c41580d48a5f385c13d802701aa) (q (ReplayFast.packedGroup 6 0x56cc03a41a18142009c016871702121be40e941098212025401680811852009c050802d010202540d3871b125e189c0d08109042a19ec90b871706610686040802d021202546148027014200b438d80a90102189c0848039012a1b6c10a83c90342450a084c095005a020401380a10e3624bc36c86db0e2e19ec90789f702120884507891f04d61e74a3b86a7242d09ae04080a1005a1b6c04a8a6f0db229ec53e80270e3609aca2092972762296a135c6a916124172084c027014200b438b89f70e36483c04a905d104e009c050802d0e36020404a8109241e417413580a1005a009c38d80950e2e441c22188410baa2bb2135c1a70e3624bc31387570db61b64072817b2ee206e410bd18302cd04260138627014200b438b89f70e36483c04a80810db619ec0848a6f059a098c9f841098102028401680270e36483c04a86db021206848c88a770599068613182cd23210426a96802c812b068404080a1005a1b6436d8095009e042410b8a0e821306840849231004d042604080a1005a1b6436d80270e2e02540848221141e01dc10bc583012e602407441098212009c0d0808300fa0854ae980a1004e00b438b86270d5251ec1da8081034e54e438d892f0cf6485c977931b160e153439b82ed2f96118c6d541a1805a009c050871b021504260168081004e028438d83c906521c3204ac02d004e028401ac71b020d00b608480a1004e00b48b4867b0c6e186c22d81a100de23440408217006a1bc424e84610c0202543a54217815210ec40b41a18342042622d802d021228ea0d0c0a1004e00b48b4867b22fa13c431b808103421bc4933843923c9068630d80352f6e0414a7c8a0e821b02440144095806a1d4433d863722d2272437885790946493404a844102fa4334441406f95c6402ca65902a805b020422d87510142009c016810d006a01bc36a81a115c6483c1988215141e160c04b899e8343043403786d5005a02840d08a0f28ee074e125827a8367046c8dc41a1821a01bc22d80270142020401680350cf6189c35786ad0372068437883292d9506863a888d10dca1184227925f160e2632037c02701420204016803508b61d4446885cf0cf6186c31b89c90ce21bc48a484610c021e443a581a100de283c64480972f7e24ea037c1a10142009c4a2824b0cf645f422e845b0ce2043446881f11296086410b920f00de2b8a0d0c081004e186c22d88d1014218dc33d802d006a1bc4230860122fa19a410c962a806b1bac01a410d805a020422d8751004e028433d849d027600d437885eb0c6e57ac357847708ea0434284879d11e6283a086c75111a2173c080822103720a0c0b3971902d900d637382a305361834507402d81021d4401380a10cf600d4016804d128a1abc95286d50bd6189ca308a0f04d615243459344805b00d4054808108b61d4446881f1004e028433d824b021a2b8c36a94330c6e45f40d08bd50de20b342278263005a11e40d941a1804e00d422d80a9021a2b8c36a808115fe186c4688ed300e9043608380358102009c050867b006a04340d086af254a189c4fd869f141e14243b386eb23a1068601a80270102116c992847508de11dc22e875103e2028433d824b0d5606845ea82cd04c606cc0e985090de215e4bd1851907c1074e46886e508c106ce28a87910e0a1f2a0d0c0350102116c050842f054a0e7403a410d804e020422d932508de11dc46885cf0142186c31b89c90ce21424375846117aa18043c882cd11ca1d2a01ac45b0102009c050867b006a132435784df0bd6189c87186f1141e0c14aa2829918723f140e9403588b6234401380a1020600d4355847709be11bc09d810d17aa281c166410d8102173c05086e723be47bc28a93f90b4d00d6081807d0106092c22d88d103e2020401380a10cf61ab4280983b0be2189c87186eb060a2f5461c93f902ce460c0868fed0342072c79f8f7920b63f0404883cb006a20e40d9442f8dd604ec0d5842e933f4b14b0e48f39f7215e410a97748c2338947168e3d0962393a22dc0a108b6549c479899f0c22020450789bb236e324a4ddcc95241e462a4cfc45b01020284479870d8e1a283a479d527259921ce01c810a8e1b0f14bc981068cd319a4507402d805a3cfa037c0810ea202840139433235a3fb480d8ee51e7e417489f8093004a0124365806e8e0b173c3e288e48d373ccc0b344a18c4e1ab222dc6110102009c050867b236e1284a93869b0e0a11d438686f10a1217ac2bc977508b628cc0cf86f513751c3624e90ff011a27dc40b918a8e0b4c94013469baa4e020425091b70c22009c050867b0e0a137c27886f10bd61a6c81789bb0b061bd4bd681028e0b184401380a10cf61c14af586f08e0b549c0408751004e028424e84e5099256b429781028943184401380a10cf6186c31b86f1093a549c25089da8d3f1d449bc4611acfe0202306c67b034e189c5d5443d8356442c21e97a707410cc610f8785007215e496340818102549c198427f84fe2c12040c0270c22189c1ef80270142020430683310d3e27dc46946118662183404080a1004e1a7c30846d7a16e3c0420b90ae8d3f1a7c439460d8102183446946d5a0ba1c3482f41098212009a366ce211c45183601386cd0c4e183422d46cd8c1a0204308d02f11a518360408027014219ec30d863722d2) (ReplayFast.packedGroup 6 0x1e443d7952700de464439791eb0dbe092435386a901424d4c00880091982191cb11850b0a060fec34f85272c51042602f881703e2009401a802704fe2aac37c866d23d60434aeb91d10d163a2c7438f7920c6417c08480090512416c82c862507e225ca086c81704fe19b412582631ef23b9479f905f021a3f0202fc817004a00d401680270cf6549c03786f90e2e077c02f804d19024e6c31391070d6a11740d0405f902e00d4a93806f03be1d44013871b15fe1c5c01686430cf606a435386a926a61d5c5838211141e089417183052d7a27ac3b9800700be55ec5e84211804e00d403786a915fe00b40d4820925c6057482f905b25da2bec57687e515b5077e013871b0e2e19ec0128c91008a3b94ac0905e83433b9482f81f104fa416a053c2df05c1028635386a10352077ca8e4025805a00d4053802500a602820aed0e323f246ea050c085006e059a012c1a10142029c012802d02ba3ff45078291116d057601280a7014205740d0872f006a00b4013862704225d34b7d4211902e086c803943d0c4e583c354826322960aac16c8b01221205bc2c7850a8343029c0ae961b004a00d401388170d8e4ae47fe415d808e205c050802525f2029c01a802714fe2bf47fe8ed514aa0aac1c3818d14d102860538025006a00b40d480270cf6190c050871b0db62bfc762815d04363ff4313960f0c0e47e458381a10d52170457a9634834334c4971846282bb00b4013934d03da001c8ad8ffd0d8d02860168295004e19ec01a8817141e189c050827e814f009c01681a9006a0094053815d0342486410781db03a618643bf90e30416076450786810522181c8fc8745237601143e687672596416c1ea8d310d523da4afc41a1841606820aec02d014e083c01381db03520574108921903a6385a108d0e3054505760168619014f00b401a82112a4e075c40b80a71c3a0572053c817004e00b40d4802503b6029c108872f24321be4a9381d703e20a44507862704124f3c3bf8b0106524e5c400816f08ea149443f4329805a082437c81f10352009c354945b037246ecb2288008423029ca93802d03ae00d4013871b0db60a7c762815da0ca4ad482c835b2851029ea938047806a205c03740258422057401a866b011a084401387231d8a1c5c90c802d03520ca4bcf866b008a057430d827507323de48318ee50d96417479f80910916011c0128af5017e283c40c8681102a1ad422e80a68733009c1088723005a06a438b92192f3e0ca4335804502ba18f4354935328b614541cc8e8b07961dc43bd82d505be1cf459f85a12c990f2e8d696510d950e6602294cf000e4c5c365432982ba00b4013934d299e001c30d832903823a1c5078e8b05225ae41e1432982ba084401681a9004e1c5c90c934d299e001c31e93530a2a0ca45078e8b05225ae4acf4329a2b6009a108c027005a18f430d81a904220ca490c93cf1c2d084601681a9004e186c31e815d269a533c00b8211279e531c01a8331902e09fa108d4cf002e18f430d86730af206a433d89c9292647e430b415d8cda08441989219005a084c013861b0c7a00d40d493cf102e0572198c211005a009c194c61b054719ec1e54211842200b20f2c30321c503560d4863d0c36199c339403583ca0a8c01a802d004e0354198872f09ee0ca41cc845b141e256c385445b8c4e204c35a867d2c7d03560f282a3243200d401681a9004e0ca49ac839901aa1d5c1488a0f0382001c01c81ed26a211062fa86b481ab17ac31381ed141e004406a439983ca0a8c01680270d4e48640d4920b06530ca40f282a3006a00b4013844107321cbc27e864f287a116a220c32903ca0a8c01a802d004e193c408872f09fa110422dcffd00a61a6a220c027005a00d4151921903ca20440d4945b0206014c28d439983ca204401343318c7a1c8c42441e5854600d4016832903ca2f548f583310bce1c1c1cc82d90ca10e660168f9f004e438cb4041e5854600d40168027066238741488a0f0882189c1cc88070b9e48640d493cf2d7207943c381028883009c01682a306520cc470e8291141e486401a81a91476074c3a881e50c7a146c80343319c2e0ca619483c9006a0cc401643e18d02098c31393f086630c0c8e34329805a194c01a92de859b4ae450742a3806a00b4013864305461c6c08294b1052a48c450742a3805a00d416680270cf6283c31382a306520cc41e5c0a11c2d0cc632186f12962591a194c2cd2a7a283a166c643052a28ba151c02d006a009c33d83c50c86616c14f916484f74604236410988ca3de2040d0b31fb242c43188efe806b00d4040802c806b0a8c0268035021200b4013827b0416084c9cd872f0d0213dc87186b484f7009c08486f903e203ac082935104f50a8e01a810920a600b40d480270d4e1a8435482a30426020cc1d83c9076a416c8e182a58d5234c4a2d889b29a50a8e08480270d521be40f880eb020a09ee39184fd044a4504400426b96d22d9c3eb8b62806b042401a8026821300b4040810924325d7401681a9004e438c0e9863d0c29074e87193ce82135d740168027010204220d8c209141d068614a8a0e8213190c33d90e328d6028437884df089e04142538213256d028632181a90dd606c204ad6191c1d02061078102805b009c050802d0212283c04a80810db619ec0d08243252e))) (q (ReplayFast.packedGroup 6 0x86c0cf87eb071a09e41a38cb50b761f4c19c8f75095e065455f929f2ace495494e888904f6371c71a8d391c8e0d5c13e83b684f709ec1db835b06be343a13dc87510f622748e688f12b1a38ec7138dbb07fe505a13cc2f71a95067e3e987eb1cd6067c1c68d490e9a4a7cab39255253a38cc72a8d3704f2390a10dc0a116ce086c3f587f50fa609ec6cf427d9cae11341ff8875113a5a8a13dc2a1253e559c94e8289067209ec43a83b705ee050c6c595670d7609f43798ef084fb55b46a5427ba39a09f46f09335248609ea150c195157d0a261a68e4d1a2909f644e91cd1532375c5778dda84f734a4ab68dbc843702845b387f50fa637ac3f58e6b06aa1e3c0ca8b03253e559c94e8e331caa390ca528d3703cb032c08140a18fd62d9c0f280a11bda0d1c65a85770b761f4c0c581951eea29ac94f91ab09d230ac6188c3303631a5c0d842138a9e4a02050cb671bda15dc5b381e50b761f4c7ba819501424a7c8d584e90423062c6098c2b1862504c61941e58fea077e0c58c3e83632bbc945956a83430b74665419f832a2c0a0aec5c70e9a4b04a7f410da55e4aa2084c195158103562da91b0814f16d46be40a1831629aa040c0fb1e2d01be0ca9570808f16ec875854d0bbd01165c88189184900d601a8f2101f63e42014c093005100d607a80ed1ec900b60168f3701ea3c52016c0ed01f63dda013d067004b00b40128059004e00d418f80450102454c8bd91a10bd617e4023923100de1cbc0808a0f1172138c046406f863e385c357882b04d101160168025006a0c7c02c806f010245ec0228ffd0c9e28ec3998a0e808b00b40128035063e0164040917b297a01142f382d92ed901160508027005a009406a803500b202048bd915300de0c7c317864f1cbe401c022883d225e452c7e940a1806a00b40128059010245ec037831f1476385c803883d0bcd02060168025006a009c14982cc80df00b40128035008f0f244f683c4806b009c0168025008e01bc1078059006a02842b985790a9619b410583c9141e4f3489386a913c20204b3592c503410206012802d004e283c9e681a902021cbc1da8fad20b628d4152406f808e19b401a802d2a4e01bc1048305014e00b4012822f0e5e01640f786450c8e17e42f586f90352009c507873311724f34a4384dd09c6092c698808122a2059a040c045141e025c040846d0a2215cc46a88f50085029e013802d004a00d4023866d00de0824182822f0e5e01640f785f90bea17aca9386f9035213dc27e86b5141e092c3998d31014e4604b2840a7808a09ec04040a19c561b4a037c0470cda028403782252a4e373c1da976d20c9028603780470cda0894a938025005a009c991822f241e22cc71580a118a201d642086d680df009c0168025008e19b48719527006a01640d4806f0e5e535427b84fd28f60ed482d8075014e1ad42b985f51c5607ba06ac2632799029e87180750d6a17d40e994d31a6101d6871866d0c2a0a92037c02d004a029c0134047806a00b40128027008e082c107806f0792385c084875125d65c9c3448a0e80df009c0168047041e438c109877f004a06a403a8101010601f434083c90daa0ed45048df31c2a47e473387850ae64bec82d841320b9011e01a802d004a01640138047060e0c1411781ef0bd6191470b978d2a15011e02383c91b9e01ba023c027006a009406a9193008e0e3c8938a0e81ab0f24016820d008e5b2c013802d004a06a405392f91462074a053d3230215011e1e48e16806b0094016829300ea00b40128293036200b401282a1053a387401a80471b9e55f48324035805a00d40124047805a0094149804700eb082c5074047805a009414e82a11c3a00d4067813b00b206a403a8047044a385c39784f709fa34c48a0957d20b64604a694075805a009414981b0808f075c149915d141d00d614e83c4804b03540168047004a01d4a5886450c8e190c029917b295e00d428d808d033e15e4507972b0d3a1e143178e731d0e029a06ac02d008e009403a803529621914029917b295e0c0c51c4075808e00b41058a0f004e00b401a8025008e01d406a9219021a014c107821321c606a4340815d23f24b2c3b38785049247442b997270d5206863e6804528be34c2086c20f04160f0c5078053041e084c0d4868102ba1d9c12496cb1fcd035601380750e362bfc016804704260094105820f0cee190c33d8035035250e471592b701aa266c507838f056a1264af384a7064e45e203ac027005a00d401280470212083c10980751c2e2f543a892eb1f7247acb93867d0ece0922084c20f0416084c33d86430cee1bbc1c780d58cee60d43b38249141d01d602386190059017e2f58440808f205c03a8047005a009c01a802500be035478f8109232247ac3ff88bc8213179c4f891eb1e722a940c68a4481ab205c90c81a90d8e2aac8f5868107c23a2c7fe863d0c3645eca6d94a70a2618e4008805d11ee09243b7857c808f01d490c805f004a00d40168027008e0cc44f892eb23d6035497c8817154d01d6016802500be52fc01a802702121c5c38d8ec5021a077c4bf8074821b56e418190070d8d0426012805f005a190c0f58017297e009c33d81a90de21bbc02381e5119d02865768adb0fca2bc202fc05f2432205c0128035005a06a401381090ea24bacb9385a10cfa) (q (ReplayFast.packedGroup 6 0x16ec3e983391eea0624573929f09d213d40864117892647041a685bb01423dd408b8dd118462e3c09584af03c1045e8e080a109260e8c1d285bb1eea045c2e58359225247043e987f501420d2c3aa85770b76172c20e826705ca0afca4e95dd2bd62ac4b76929f02061e0ca7b89da85cb15dc2dd85cb05ca5274aee96ed0f0645f47409144883b16ec0b491c10fa61fd4050834b0eaa15dc2e5841d057e2ac408180c7052e0a74061826d0796069c01e936b0e59107607584610d260b94b258ddc85cb0d3492484db097a02d65898b8717160b9405a854126150b965bb8b13029617e208bd1c10b763dd42578493069a028408b8dd118462e3c09581e183122b9427481031c1202c42924117a3821fd40508493074616ec7ba834b02c61d541d28339022e099413381e1057e5774af582e515e60bb414e810315610b96257834d02520b9410e8ab1253e13a408189db0162249c63a8bbb0a4a31f215fc4f515610786347912902a6167c0a485bb1eea12bc1d187550aee0e941a687d30b96128cad3855f2b060ff415f95dd15e60bb4a7a81e10cae010c1e98625084a0fcc791873f0f4e23fc48491cd11261edc29b8b590312381c20e8c16857f1d542bb924921b254a457c82bf043a1e0c2fb89da894703ac1a687d302520b9430084a28c1b2eec0c48b2a8947183416688ff01ce47343dc86b9055202c40bc8bea822f47043e980a10696054c0b1859f0eaa15dc2e58339022e128c2af8ab1253e13a40818b3f018e0bb4bc1840e894712bc1a6812915624a7c27484f5020602c414b826d2282540c25186931bba37e42928dc8822f054c0b185a30b3e05243aa8577069a470405080eb08c21a4c30a9187022e185c86c860c8c2f03ac1a686010c19185607587550aee16ec2e5860d2492136c241860121b2157c57c82bf0f0617dca6e8f2a8c1b592c60c46018252492426d85f9097b062425e45f996262e1c5c586bb257d152e27a935e8a9346f4b7444a39d7a3a7c2308a4b09d213d42514493a38216ec05087f50b96124c0a8804721d6176c2a9855d0bf20d1c65385490a96180470f454b808e3f3cbcd860d1b6a152c68f97ef0d7a42722a5d2550a9518361a38ca70c031a5482a45f9892647040508d6f2f365694826446588ca527c6db45e7ab262ac45f584af067206245c68b8b0b661aec05a8e4a8a934ce495392108927124c8e080a10fea15222bec5112c7115262dd8f750aee0d1c65381570b76172c2a491ab09d2132470d8ea1078626ba2a5c47915c9152623c8ab08a634a7cb3a963b021b37dc70081031c164ee4058810c8a4b052ca9881788a17142c60c851ba4ae306a285cced24ae378a25ed249182e019c7714493a382028424944a3971e2ddc5898b8d17122e2c2d988b088cb1e24232449397d6353c6b7836d2099122e5bb836d162511e677180f91e7911bea3b93da88db4f548214465a9422ffa220c69312023c44220427d86aa1e2c1d391cb2f2a2b24ab68aa28143119494f827d0b7602843fa87eb0aee24c46ce89d91eea35e48d584af09d236146c68693089a2da40c58bfb02a244840b4811b107e4a446c9446584fa1fac560819516d1118e0a881692242474c1e544619df603e47a740998aee598c0a881372ada1d5404c817e88b704dcac1916302fd110644b89012cb50f0e1918530871f04dc1d042df89b63dd213ec0a10fea1f4c19c857704fa0d1c1e1927b235613a4257844105be32b465d8caa85bf0b7c92a838d071e53fc4888915120223c416688870d7a33f216fc2e103160b7c5af44418aee46ac3c58cb31b024e7c47f91cd29fe35241c6828887c32f3465d8bce878709f41a380a107561fd42bb87d306720a941c6827b2efe1a54198c331155a291ca7f835b05ee47da198c19516aa53fc1ad8911152e24041e182cd2cc62d7216fc6bb2f0e5b5a166c693283509f605085770b761f4c19c827d066205447ba84af059a4a7c8d584e903ca0f8409b979b02fe0d34058878b05be11049c18cbb11fe5e2467f44419ae233f4c188d7a87c312bc1da43cba93a23d40d381ab04d90ed63c582df071e53fc488890127722d746b885811af50b36050833104fa0ce416642b5856a244204cc5bb0b9649240b48099086a23ea04cc05b0132103c2fa85f70f350e6656a8cbb15a50b362dd8f7502a215dc3e985cb076a55ccb3182cd07960e643aa81372ada5e6c0bf89ef093610d42af924107c211049c188ff239a4cd40ca8b46888306545ae43e195722acc55a8a9b07aa1af475243cba9fe244448093b907950ed62dd8f75095e05442bb82cd076a0e643aa813702fe02c41e183550d762a64989891510ea23ac47f88a3076e1c4c24982f30c9615ec9e28782876b1e2ca7f891112024ee41e183b507972d740ca8ab4876b49241da43c396be065455b43b58e9a1aec1da819516b65f6425e43b5948e1604559439996aa0654556438f9a8232ec6a1433184fa02842bb85bb06723dd415291ab09d20b84194c18b05c72d7c65d8b5c85c32fc465d8bee85bf355465d8d52859b2d5c0ca8aae856b2404a0d42a5854a29840ca8b0e854b062c151c18f148d09f605087f50aee1e2c3e9827d253e49ec8d584e9051207946ba8d811b12284ca528d0285132d940c58bf684fb1fd413dcb65032a2af210dc1a704a102865b387f50142) (ReplayFast.packedGroup 6 0x470405087f51ad61fac1978099238216ec05084792ae62ac48e080a105b202848e080450fa602848e084610916099c0c48ddc84cf47043fa85bb1eea0d1c01482f301425f6c13395eb08ce45d417283a5053a5adc4ed92450c19122e1a3833916ee2c4c2458b8902964ee447f80e7239a1edc2a097d902f111861a3846088f32ac416c839117222e2c2a18b88881f1a4c6b1432fa382028455891c10fea028404c84c9194e386cbed42d985b22e3a05ac6bb16860b3204cd1c101421fd43e987eb065e35ac1a385772cc616ec7ba84af249202d404c8d6d1ade44a45ac8d651ac2160469e40b595620d1c05a839183122faa197d1c101421fd46b591c10fa61fd405087eb0b763dd425785772cc6172c6b78d6d1562329c34a834b02ae0ce418e857d2fb50c763c5869503fa53f447588ed113a473448087b52dd214f42bd85b3091e380a16fc5c7121502d65c8848b14962e445bb878f01690b660c48c2283c3050c789410d82863aba056cb7724862db2014c7eb005102ae3c795ba805347043fa8029014235aa014c029015a1fd48e080ab0eee028494e956701d616ec7ba81030196024c37981e1068e329c264810d21110786ab3810301961bcc06081510b7605a494e9121126215dc2e5834b07960b6418282df03c200f4af593e485b316ec2e5830918ae5e6c16c8ecb007a583c249812683c316ec18281e103720b7e182942b074208f694490ea81a35f747bf40ad815600a40a885bb02d24704056838d061202841a387f50eee03442648a3f05be2ac41108467045e2ff40fe8d6e81a30d1c65381510b7605a406883190722094446d8ab1135208f2068c347194e05442dd81691eea43ac7e7840f28560374068813b25122ac401e823d04a2126411040ad815600a43bb91c101420d2c18e8267156235bc19780ad2f350cbe233830904420cbc14e83a088cf5f64be8432fab4a0b9218ec0a1238202ac01487770b763dd418e979b026e44644f7832e863b1fd405091c1015600a43bb81510b76172c1ac834b1eea0ce4184942b03c209840dc8d6d063a0e847e7840fafde0cbe11e8ab0863b1f4c20e846d047a0d3435c89ef146e440ca32845322520c7470586651c010c763dc891112020b346b1423dafb62ff437d97d683c30544136822103c20e848b78fcf0d1206020f0c29105263f3a0cec36d06d62f7a049cd1d1a4100a68e087f5015600a4182823d068e16ec7ba84af01261ddc3b285770142172c558929f126213a408180b1065e06741338ec11ade0b6493491751d190676257830509d2040c058832f0aee46ac94f87770eca16ec3e985cb08ce5d146b79175033a37740f0812b081e0e942518169029205e423c86fb0d760c7477644a3834e00f4b0793fb092717b4b0393b4881f02c4274929f095e16ec2078169029205e423c86b9226511e641a89191062228c3dc972d0f161e3c6f0440f834e13a42e5939124b600f463c93a902664fec1788517167d06762e5906d074a0b6c0638e990abe103c2f5960f0339119e1368ec1012e016414993a8865f2eec63a8c8508c62cac63e812b0a4900a611e834704961fd48e085bb1eea024c05587770aee028455884e923560cbcaf5826504ce040c0148c572d2a3b02014c465074608846b7822f03fa3c347af90c31fbe00a481c432fa3821fd40508093047a0d1c55885bb1eea13a41d180ab0eee1db43b283090aee46ac498929f0b76172ca158103065e098410481b9037647842338169243e167c8c7446782c6555c093939124b6145c0748f63054d0cbe1368221057f025c1499484847b1fd48e085bb1eea024c05580a10696119c18282bf0b76055c0b48f75194e043411e431d80d637ba11ed6a702ae329c2dd85cb04a20c64191831d1d3254bc2d3832f047a578c55844678fea02848e080930b763dd415f80a12382024c2dd8f7501561ddc1a581570eca15dc3e9830908ce16ec0b485cb13ae00f446d911b024e17ac9cc85170abe2ac4207d29f09d2103a233cca7044209440e388bb020629945738ae514962b14095837324362184b9d41fd8d763592086ce1b0d2a13d457240ad85b20c140564093821a0d1c05591c10eee0284049826708c20c146b7917505ca0b64056cec118ad024e8e0810d068e02ac3bb80a108c20c14306824b2fb611e417282d91d8207f4130914b01f23b6c7748eed0126119c309864d015911e68ba804488c72eeca518c7488c30e8c23282e59e8203e4773419d9f423bbc09e8b58821b02848e080ab0fea1db43e985bb1eea03ac086868f099259a426d85e7008904362dd8ca71eea5f6c70d86951846152c5c740ab88f2043424991c10b7602843fa87d330260b941a385770b763dd42e5841d074204dc3aa911913de02ac558929f2242559c94e95eb1ade103c68e8ea30abd02ae09b824b0aee16ec0a881730b96174c230929f2ace4a7423192411ade34748518f51213e067423380ab106d11865738ae51542026435e8add0d26428a20ec1e515610b962dd8f7502a20d3419c82e50aee172c34784c90afa4a7426d8ae715ca2ae456f878b0b661aecc1142e5994e0d2c18c89ae83c3562c5c7410da3821fd408680a1068e124c23c82e5068e0c640f042e58b763dd415fc2bf099107864d78ca6822f1e3cb5a410da382028408b8dd3184a02848e08b911c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6636e930f07b1043e158810e871f44641c78fce872359e4a56435b8e7e3d9a198c7e106510b363f082cc865f1fa4a2086de8653542476794fc8423052c108431986c63ca2171c69520450b864f4855b22610b660a391fb0bad0b362d794ad097e4d92150c6990b6a1eb2144c7e10b5e318ca56427d8452511480c81f31fc908461b4959c83fb1afcb58886a83c322ec051419f8216534412840d5a8821b8205ac71b28820942056c7d5059900a601491c4813316d4927846880e33bd40a19056808f369c2324029805201c43fc8b5880531fac04c929f033e01c42dd87f900521f4c2e58339015a1fd47ba8577095e13a405a896702c6527406a834b2252011c6b185b51ad61a4c3d588ff05b2052c0f08e0b1d2e17120f0c14b0b6a44a434987ab11fe47344338173020213a492b850b121e1ee413d8d190d72089c154894304d9011e2dd8f7509d2358c2da80471842146c6124047a252172c2dd949d253e259c7ba81011262011c8909119069a0f2c09b83a1046609b48a089431f620aa439f86b90f5223fc8e681311add035603885bb0ff20d1c18c8ca6816b02643fc85bb0fea3dd427484af015a4a7c03887d3067202d46b540ada53a026604c80710ff2590204cc0710ff22ac43f5809900e21fe40f08beb0ff2067c2dd802901aa01c43e980ad2ae635bc6b192571ac907863fc87f500e235aa0efd2431a9102663f5819f01aa029c3fa80710b761fe401487d306722fac6b180ad1eea55cc2578d6b0d2602646538347225235bc6b287ab03fa2d0a04cc0991add029e2d980a681ab00a406a80710ff20e44558419f8ff201c46b640d58b764924056407180e203543f58b6881ab035494f87f500e216ec01487d30672062c0cf87eb0aee3dd48d584af0202077c2968bfb02364a7c0319119025204dc6ce8d850882208c91c81470ada35e20efcbfb036305440f09118833f062c06a929f00e216ec01480630fa60ce43f58e351eea310c2b6810102a2011c0b49119069a046c09481371b8e0bdc0a3882510f20eda084d26104fa168c003898c81ab1fac0388b69021201c60d887f500e20ce406a82e3033e16ec7ba84e906520a220d8c7f500e20ce406a82e3033e16ec7ba84e905c22fda038c19f0fea16ec7ba84e900e20b8c0ef407185c6067c3fa80d50b760ce41a38f7509d206c403882a103160842038c02902ae067c2dd87f50f623dd40b48037020213a4171834709924a7c2e5831924b6049c0458517078609447f991432dde085487485eb0c1204349da9111075e0c6c8358f7b203a3fbc89980708363067c2dd87f51eea13a4171834701aa4a7c3e98cb50362062c5b343198b9614444eb83c304a106c66158c33186206c461f42e3a53a067a150cb3b167a32ec5a0421187c22f4a0efc0d5253e1f4c5b3821103bd09f693085a324d600344c641318f721eec3c5878f0e9a369206ac029033e1fe43d885bb2e2a3dd40809119026205440b4803704fa049c94f929d0b9615dca4e8137008e0d1c1d091212ace04ec1e5823304da45047d8873f095e1f4c19c82e3076a0a8406a8d4885c709f41a3819f005216ecb8a8f750202446409b9567253e1f4c6cd8d5d16ce352c6bb90bb1b150a861da8d8084fb1fe41a5819f00525c5494e84c902a216ec3d88f7502d2011c0809119026200dcab392550632049c37989d704a2325cbe78fcd21123e043fd8f4884f71e3c18b425d84ba3f0a13cc1570b7605a20cfc2a5033e16ec0148339015a237c924957304f209ec17188df16c909ee3e98195157a0e6413e891112020b3455a427985422d9a0cfc2a5068e16ec0148339015a15d446f9249033e0e343e9827b283a0cc20cfc0290b7602b446f838d0fa60ce40cf832f04f22d9a197d573065e0edc55f887519b606545d2419f833e2ec2197c35b159a06545b9431d86c25522133c05100aa447a0f0c16902626152086cfdd12e102b60a880ad002e4ac2056c15125621d9c0038015009e28da050c56d028d011e7e78101008d01160a590d28053470405087f51ad647040508d6d063a011494f87d3014247043f587f50b763dd425784e900520ce413380b50aee03ac2e5832f0d2616d4056834722521eac47f82d9021a054420e949d0de6024c0f0410d8b6a1a4c89487ab11fe039c29892570a16306c095814b271902b628885bb0b96329c1a584c9021a275c0ab83c301590cbe18e80a12382358a05acd6d1ac602d46b78d611aca07f447340b59c261e2c05a426797222e3c5c48b8b24ae099a18ed29d00890b666e98dc92c265eec6e540b59c2635f405a8e0284cf2e445c78b89170e2e34c058b8a815b050c770824f1d91026618e84c31ac901163f591c101421fd46b587d30142470404c804500520bcc19783470fea16ec7ba85db02a2172c1ac82672f3655b43aa8137069a560c88c80b113de02b470f8dd11bfe347c3c793352b2e244470481690caa55cc98a80d9023637d447a93011c2102b6207834704ce04dc88c979b0eaa55b419c82f3015a16ec7ba84af02a2172c1ac82d9093610d42af8d6f0a2e21c422d95351da206e4112864b1ac60b3448388f1269233e216cc09303c25274995426786720d1c6b68d6f2b4a358c16688ff239a4b9c69e40ad96ee2e445c78b89277223fc8e69335015a55b45a6410d994e386c264810c808b) (ReplayFast.packedGroup 6 0x1192315c0b30c561c2a3c4c5bf23a91c2e0a8978f238202cc5c0889916f61f843498705170a248c5be93b716961af4a9f92dc8e0b0d2434ec1510fda4efc0b642e9a3821a74382870b05d2365cb6d818d0d8d1c2e38291c10e1656f461d470b8e0a1c4c3854705a3821a743bd82e90e091dee4bc87d50fc23662382c69d0e0a47043bd8d950f0f065c55e477b8d3a1c148e087e105151c168e08b630fc21c1417489f48d3b470434e877396ce1cce5fc818d1b2d1a768e0869d0ee62d92174d5ad06920a0c18383030166173c3a887ed078a18f4aae95630a5e0ba4083469da3820c0c3bd87870ede0c1cad6834901661a74aae8107095e18f401b8063077a1dec181811b23820bcc09682d90f1235646cc9243122620940a385670ada363c3998d728f130e243098d0085b316bc2b582d88d3b1dec3b795ad06924704183830301660f143f687650ef21a743c3cbe7031a351a34ec11b05e604b434e8d591b322fd49218913122e209441997570162040c03180370a5e051c39985671b1d1a76afb85af0ad606343c3878d0f122fec3a6900f0d3a243406795008f132f643788bfa8f0f0634096828312c630543788bdd0f0e1c5c6068923181e25649cc924c8f0f046c179852f1816040c035864d09a2224493c477b86062d543b783072b5a0d2405995f70ef6557408384af0c7a00dc1de834d060647043c38b630b5e2d5c3c68b69161e1d347ed959b16b6158c3998b608f0f0e243098b468ef70c0c8e083c50fda2d545b18b57161e1e342d7812f06ca052c49f8b690e9a490c7ed891716b620cc38b817916ba02c4491810709ca2d7a3b9cd950ee306345fb46138392184a3b7d1c10ecf1d9c1458197031a29823b3cb630e972c3c0c88a468e7b31dc0cb8a748e6f06346ac47338b7e57dc4218571252a452cae18c468e2f170427890e68db7133436d470d877a184a383d099062240f2377c1f103920a02309c6131ff51b861b894b685033fbc45e94bf297a407483782811ef5184e45e94bf297a409484682811f0914862d1859308f90dfe03f810302161394a7940b3a38202ca1b7cef52efa3f421a1c47504e509ae99696f481671bbc1818707060602ccacc85bf0b52163cad6834302ae4d741358307236e0dbc1a68c5d17ea496c5b18d971a02351c08d82f31b321e2c376874d133200943cf87d510b2216c32a89130f7a184c35c837f1c923964275984d1e66042a1bfc5670a410dbe1a191a7078a045487287f7230617bc01e86e0816709ac183834305e60dbc1bf8379051602cc113870d02cd0dbe38b826b060e0d0c179940f044e46dc18180b305174f745fa40b396e22cb45298b51163a2ebc3a681c906de48ac059954b05151c5e1a1941884d70c0c135470dadea00f4134426b84d61c1e1bd83430462503c9d990a90f2e43949d7426b84d61bbe9de837d02ae0d0c3fb86ef30be4722377d78f060e0d0c2f7870702cd11965248a59148a0dc437788dc84d70c0c135870d08ca1c342b5826b060e0bcc09691b7031a2f8c5df8c431332217c42d88291226065c96e8a6b187e56b408d814700c601ac9eb810a8e2706349d5470d84d62dcc13591b70e1a2c84acc85bf0b5256b408d834302ae4d742e1830705e604bc5a98b2f176a2e8c5d4874d11ba14342b1885910be200c32a88c707fa4c0428f8edd17360f4c5d885790cd65122386c26b0e17295c5904707ac1e1b82135c26b0e0e06345f3470784d646dc1838707031a1b4a383c18d17f62f643788bb684d709ac5aa47058fc2279a135c307161e2c948db82f304d62da43768b4686eb2a741ba8a628de326641b886ef90c24b9a376c12f2bf6486a372d4af1d291b86134827304721ab236fc67b0dd91b5e36b8be88db7135c61746d797b24cd45fd426b8ba646dc13546d58f724b9c35e8bda8d8f1b1c62187db187d1b4e5fc87d7236e2fea366d1b72dbd1b2e3fb933f0cd62682363c7e10fae310234fc4b916b51a765f38bf1201e12fc9ef43dd87ba147a34bc4cb27bd19a602d843480d301a4a01441b914e541420d46658a02042a329c7771d8110b63b1842c8ca335743eb8d5e8c9f60845604645b0322752236c38708d9190e37d907e8c7b5574081463982022672318d16f0b4d18be3a992628c57065c5574619a63619b4bb4862b2286400400381ef2a59185e52780dd1246294230ac66b2cb1184e3a68371300518467fb83328c1b4504aaf446f872a11ba2a4c54925b91826a5f94db0e51076e0ed82952a4511be0ba846f207d180625a917280df03ac03740938df2024a2fcc20d191d179e14c87048b8b197cb65452d8fba14b228dc5510a35043e0a6810e8b031f6c8aa457b8d9a18420d2c5b70349018609c80608ad3155c4b5454b8052059a2a2c5f519350b4e1b382d28a83154495141618036058229ec3871f3514de1818ae88a630ef42b4452d86aa46ca292c3071e5d146e2a28cee8a171d4ca9a44c386e24f4225ec7d524ad128e86a8fa8893307c4922449381ba04ec978423f8f3208fa247d39b2bf2096a245c7e1266d04c635e813088f32224a608e6a804b1f4c0124465831a3012230c6dd2829116e27595c888830be47df90192bae3f5220ec24b1e4a575c207cfd12b123d321f0c865101d0f2e34c9036833b0d540ce43c3827e3e621dac6c9245251ca1d7c4fd29bd)) (q (ReplayFast.packedGroup 6 0x2d84334c78b0b5e158c486874d16a909ae26181130166029c1e095f707921fb43e991c107521d5413586598b7e05c4bb18573252a278c8ac83250bfa09243569552864b16fc0b6859902e2460409993f92a9e042a135c26b031a2fbc5fb856b285e22fc8e686d684d72da45ae8b65161e132c5b09509117e2d1c8e6890e822702ccafb80a707820f243f695ad09364d741e685990b46044cb64826b257a47e419281712302133cab2810328d2015421a4325816656b49ae8113014e0f041928127020600f4b55426ba6ba044c2cc85c121220f34afb826b075214c49fc87550372040c0938657026619a2261c5af014e0f041a683c90fda1f4c4b095992d1248342df86590d3a15ac5fd8bef17ee1e2c261942e8d3b2c5c5918b11161a2c7c58d86978e9a1af42658563270919660c68b6916ba2d942658b610e1a2d52315c4b50c021aec475870e8c271b94492460d8016007c08a872c8b5b07ac8bd85f52bd618ac3c14531a8e209ca267c0cf2605130e8e786d484d7130c135810302164f04bb784df29e65bd48ac85ed049109aebd6826b04921a042f683df04e5130e93384f104d6041c04b8583292a5262224c78b25ce1ee46a486bd1a190ef62bc80830ce2088c1de84492cad126e4b28716879b0f348f2813a87af040c085849b01d10dd604196a484ff09fc99a40b3a38202ca1b8c5732bb502ce14580b324122fd41b8828b032e02cc9048a6086e30a2c0599209161d0a2e145818926fa2d8a145d37d157509fe1eb89168167470405941c9931e4c02059c349014e1a740e4827f2f1e1a5caa68d49016637145658dc31b7234342618dc1099e1af438888eb239a4cd41b88da28167072414580b315990a2e1a4827f0392029caa68d490d3a5e3c34b828b032e0d24053954d1a92135c3f086972f1e2dd41b88b6f0d262d245b586bd2a7e4cd2145c7e1159e2a74563878b0d7a29242b5942f117e47343dc834d078109fe0e48d4703922f9c0c88aac815b02b4a378a1a839307246cb8349014e0a2caa686972f1e072434e827f06e21dec29892e7122a23c455d8659222635fc4d58d9486e30d2439e428b86e20724145437183922d8a13fc69d1b3207261a480a70c1a553434b978f06ea15ac0e4869d2096065c3a68aa9160609fc57b83710d7a16b426593848c1b0dd40e4871286eb2d9c0e4c5af26fa1a741a483750c2618343eb86ef263a5e3c34b81970e9a15ac36d836703911b6e3a68ad315b22a7c26586bd06e24e12306c6130d3a1832309c349014e553436d874d0fae0dd43a5978f0d2e291c5a38cf516ba184c5b246db8d3a2da21bac349014e553436d81970e161b6c9be80a72e6e1e2c3a687d70ad616bc1a480a72fda1b841ba470b8d3a4df436d81970692029c53686e186fa0f0236dd37d0692029c370954d014e5cdc1a496a90f161f5c2d7870b06925fb436d873d86fa1962386c78b0e9a1f5c2d78563121a0dc45a346db8e9a1f5c36d870d17c230dc6be83710c271af4309934a8e1b1e2c3a687d70b5e158c486837117b11c2e55c85632fda1d34522889906e224321bac37514d24ddc533470586921bbe053954c8dc31a749be8349014e0f041be8bfa8d3b029c1a4895c83ff401476c81ff1f651a5e1a480a72f61142e9bd8a60877b087c285976886eb0ef452f837106e9196605383c08c5f1dfc4938df1124918ae9708fba8c2f15e43174613a46e5e420f9c1f31d9914c6a5b86e106ce344a28ec6591b29130e6a487d51b890ef61b9837485d316b42d58d7c83932af455a8ac109960722053c3bd0a620c1c05341c98b5a4f7a053d1c1014e184c6cb40b3832e2dca053d1c1014e3174592819714e1029e1de82e906921fdc1e29113069a5acc8e094072f1e482405987890c2e351c30b80a71b322aec5b18d7f1b1e07244cc8567004a216442e879f0caa214c4ca851d098635cc1e988fd1b0d185e9ba87d703924fbc5aa460d832e2b020e4c1c90e1a1bba1dec2e9077a0c1c30643bd877a0ba40f8876f0c1b56b41a480b30fee4b5c1e2955d0c7a041c01b84fd0a5e183479987612a8e496a174c34901660c0c18391c105d2185cbc785310d3a317c8e0862b0d2e2c9234ec7d3280a234a34bcc53238231742d7856b14f2175c34e88bf239a490c630462b8e7a2ca230bc2e923820c1c84d8b24877b47041838a4085d30ba429883bd2382365c1748531077a184e9d18b668a630c1c1a480b32b5a4754afb85bf2de64e442988037146e55749254531ab5a55541838349016618f408183c50a624f02232c7ed277d0ef6174978f23820c0c1a480b3077a119430987d3004a1e843bd838b23e60614a089849264e160c8134613a38236548e083030c2e351c8e08abb0d3a35fc6cc86f10a86444c68086131b0d185e8e08b6288cb0ef4174978f23820c0c0598b7f1b461194382877a88cb470456b8de51bb2133c34984651bd21bc42a191131a26377c309c0dd1f9d11961c587ed23e60614c249327279643721dec303077a4fbc1818b54877b0ba4bc783490c560ef423287e10f0d1196393856b0b5e065c34e8ac1156a1d341b38696877b0ef43f08b64877b18ac183830306921a745b280b308ca0ef488983870c251196bc782f31f9e43ac094846521d604d47e793d506925dbc49f893d16d200841b38167006e0b92232ca590c2e) (q (ReplayFast.packedGroup 6 0x243493384cb198d06463c586030e9a17842b185ab009a135c0c885d70cb22f2445f895702a247349db958f1991180e3a686f900d217842b185ab009a0d9c9ef84d7099612fc5438cab195a32a4a4a8bb323fe4ca2034c5e10b56013430191fd117e47343818069194a490c65140698e061b5c2f085ab009a180c8fe88bf239a227437c84110ba6055c1a28cb50dde1c2438292a1188a1c2c90d88e900d24edc0468509167a53ac548470b8bc21c0c36b8a890e1606445e3470b8c0617842d5804d23fa22fc8e686d70e0632d438487050dde055c7e793b70162160465f47098bc201348788a89032e2cd2382c5e1150a065c59846ef809a0d341be837b25ce1bbc64c4703a4121c0c5e2406994ba17842d5804d23fa231447888c3111e134437c84110ac6174c32680691f560f4c1ea868f179a1704b6747038bc253ec36bc5e10b56013430191fd117e473465a86d724120c0c9068703192e243c99a8bc88e0717842d58603196a1b5c181920d24121e2c02691fd1182240445f91cd29ae0ce43d5868f194a2f14a0e9251176632b236bccb50bc216ac026860323fa22fc8e6889d0dae328c90d8bc48ddf013448790f1178d1b5e2f0804d0dae4cd48788cb92d1214cc65e8923197d1b5eaaa85e11932444c47497111f9d180e2f086d70c061bb60cb8a868db705448eb87f7060e4c6c4c286750c31180e65986d70c0605448eb87f70bc2158c2d5804d14862cd426985d7117e473492193bd166d180e30185e08daf1b5c65987f70db60d149f18bc48db732cc3fb804d178a05448eb91212aaa1b6c37483070772334464c8cb906d641c2374c7f70dca171430c46e5809a31140f380a7227a18ba36dc15123ae1fdc1e28951069a32d43c5804d02a2481c8898cd126ba32fca528cbc8daf1a5c59946d58fee32d42f0804d068a0f14aa6895106f20bcc62286ed2ccd1a5e0c685e199625f3436a86d7196215dcbd286db253a49ec2f084e903162d0459e869716751b8637494228db71b6c521818f0dad1b6e0c586d799621b5436d85e10b761b5c2bb85df2ad24a742748bcd0d2e2f3a36dc60d19611b5e2dd911d17a51b5636a8b4519621b542dd8029031647545eb46d5ae1e32c234ec4cf0205194e329836e8d2f32d425e86bb11ce32ba32cc5af2b45190e89091808c1b16ec01491d48b5b03043084449885210dc2af43bd83564d6a1a4d75921190c96192907b21061bfc8424325864a1c243819088864b190c83e427f88a21202135c6bd04524cd41b5922884af097c84541eb9f863ed413b8fa883bf441cb39413184ae4092089d1071e6102ce0f582ee808b1c141a48044814f44b4a579138808b02cc053804507820e2c1be83870706444c1e4834d0cf21f4cbc781512b5a4484089816d023646042d485bb00fe09ac1de8d970d3a11242b585d7117e473413f813103be37aa13fce471cc64bdc71a426b82a205b42dd85a90cf2044c890918102360d3403f83bd04d609fc1ba8911122e19544638449064a363c261c56b28b10c96a848324889312bc9f6857a86eb04c49738d4884ff36649bf8d9284d72da45b0826b122204c45b2426ba702195428f8b9f16ba4bdc5ad407fa24246049c8863d1e66557403f8a36822717cc0d385ff2bb1011605980a707924704ad687d30fda57dc08d826b04fe044c1ba94d70892365c02285bf02e215cc091816d252a133c0838103243251e49fc95c32a8d11261ba8113014e0f0414c95532a7a09a2022cd991b2a363c6ac8d7f17ea351c022921b1b0e24440678655020e4c042728d7286eb044c13f826b0166029c1e0834d2b5a046c1e487ed0fa647042248375187638fc7328bad1cd234cc72d8de70b9204ac02293350a1a16c40a5878f1ca2244448b88090caa20cc225930102f24ab4717444984fe029c05983c90fda0f041d48755022657dc8e0865886eb09fc05380b307921fb41e083a9022609acad691c11b32046c6ca837517ea363c6b98d7f1a024c04454890e86eb496c9c887552bee15e41bf8375024e16b43064113822609fe13580b32b5a046c05383c90fda1f4c8e089612b325a2490685bf04fe30ec71f8e65175a39a46998dc31cb643c44888913122a195442d88a326022664b188e2f2986323213fc0b32b3216fc053920d2d12258413583c1069a56b408d83c90fda1f4c8e08b6304fe112448886551b1e0c966bf8d012602351c6b986f1077a317213fd1c11b3109ae05995f7014e0f041e487ed2b5a470413584c30d2e09fc2df81712ec615cc091816d252a166419294d7099e1b52192c57302e20ea43aa89e322b2547c192427f8d2e130c13580a707820d341e487ed0fa60ba413f94d70dae15ac0c68c431862304c61f8c0509964dca36bc2e917462e0c5da8bb116e62ea42658f9684ff1a742b5818d188630c46098c3f04fe2f8a34ecba317062ed45d88b531752132c7d346978226130e13580a707820d341e487ed0fa62584acc9689241a16a42df84c30ad606346218c31187e2f8c60284cb0d7a4e1a261cba3176a2ec45a98b730d2e2ea2135c4c30166029c1e0834d2b5a57dc1e487ed0fa6044c13594d70d3a16fc0b88573024605b426792950b321b56083810328f2551c3af874513fe54649fc469d8d3a06345fd8bef17ee1e2c2b585af099624343a68be68d3b2da45ae8b650996) (ReplayFast.packedGroup 6 0x43ac7e78f5d0a9a154c2ae80cd2dbe1f3c9df97a11009034e393804526da2fdcaaa920902a2034c007936d17ee1c9caaa8d03129a05446cd8045009a274c6ad939306c60a1c92581b506b217046c084c907950d66022804d02d200f4a404287a6da2fdc39395551a0625346ad8363008a4e4c0a88d9b0b5e2d942b5804d07163674973874d27be244425789012b52041c9f68d81050e571c379935d077641121a3c00f060e57ba157c19916c904ee0cc8b0e81cf003c0d5934681bf50f4137401f8e9a04bc3c7814b01ce215c43391cd2eae5cec46e83170f7a02c40e382af1a0100761a3804c802f12ac833400f801e270c00b8199127d005e1e789d0801f0d6406f83cd0bfa17c402286b10276003c1e8801f0c0a007400b8361048a5394aba84cf12c20d1408183070d350f3e1ac80df027613a449887eb2e8d0d6609d84e709820d641e7813b01be5a743608679098a545450244c581be0f342fe85f1008a30f435a83608983037c3608955129e037c1e684c106b204ec27585fd0be228744a384c5008a01343fb86b512a61f5c34c90dc89830f3c09d80df2d3a1b0433c9355142a25a40c6894886b30d641e7813b01be5a744a786c10cf2064c49a4359879e04ec06f969d0d8219e4a8940df89820d6406f8947123618340cd894e89830d6406f8a29128d0d6626085bb2e2613042dd80290276173426e815128320d6226ec0df205a06540c5891c899b104c78544c181be130449689288983037c0ca89c687670df4a0740df808a003c00f801d0be2005c06f836129ca0d148a1845486c30114026800f0be2450c12840df808a04ec2e685fd079e00742f880170d6a1abc2e0933d07661fdc1b080df02a24ef41ac44abada23d32230c02925a5115612d804c84df26c4137804c876704ec26e86dd21e90dd61d9802486c304ec49984dd15fd09c62d1859309da11f208fc271023e01321aec35d17ba345c1b08d1086bb0dd41ae94ba86eb30541af8c0886a70d4c1a88be481a70d14900837d0b5a4f6a026c04d0bc2174c65b89871312034c65387ed199e2ccc904921523e6065c65187930f222a1c66887af19e60c1c4c84191860a5ada0b5c9a5272101a60a893b7027644da026c04d0bc21bb4599404d809a1784599818d178a01a465780d3194e5d8c2df87b102a24484aaa816b0cf2261c47a404d80d232bc2f08b33031a034c6538455095605448eb8461068a01a465785bf0f6205442e883592aaa448419c8cb50ae6044c2f0804d069a444c1dc86e50dd249cc1ba8083122224043f9873f03224672255ccc30bc111560698ca7068a0ce465a85e1166606342b587f7077611542558bc917a6286c5e644ab81a6329c0348caf0b7e1ec42f0804d0ba205448eb8f352aaa3f3c1ac80cd2496265c4c589931fe2260a230cbc51312261c7ae445580d232bc2f08b33031a034c65383cd178a06464c3975280d301a465380d3936a1782034cb330d2e01a49048bc480d301340c8834519461d3406988bf239a01a422a8cb524364b9cb0f92bb069a1ae423084ab0d7612545e99555194112ae5e79555193d118629990fd019e2f0a22ac0d3117e4734651804d08c2115425585e088ab32d40c880d3117e4734651874d068a0134b0f92bb0d7211545989415167a1aecb598b4088ab328c3a6804d01a622fc8e692bb2c3e06441a285e110a21ae42f09415032e2a44b5986bb152901a603485e108aa2a340cb8b3888ab034c45f91cd194601a402684551796118690d8cb488ab0134aaa8cb52c3e3272069c19100d217842e9804d2a1211540c681972d12034c5e58a8d0a663392069c5e1009a11540cb818d2a1206441a281570ac6130452e8a8f24020df47e784cb2baa2a54548846101a61842260c04d0bc211540c695090322158c26684c1285e12fc5e6853319bd13062f0804d17a6338c29984c0899b328c2f08455031a06441a28563099a14641be92a119a114662f0804d179a2f0caea96c3179d133665a8519009a1bc43828c4489835754673445580d2064402685e12a1211542b18a4316725a2459d84cb2baa2d0459e96c30a662cc436a8b0a88ab055c2f084d7099a130449c893716722cec59e8455168112262bc84fd0fee19ac30a872f0cf6610a0c8c6030322328c36b8cb30e9a01a42f085630b56146428685c3009a32949218367122e4f7c2448bc519a21c1465446d780d217842b185ab009a1b5c2eb88bf239a490c6668cc509fa1bba36bc0690bc216ac28685c3009a12bc3818cd9199a339c921840512221b5c9f68bd28daf1e3c3a686d68e0712bc0348519196a1bbc3818bc519a21c149f68cd48e0b4e7433780831f7a499c9714703809a490c488878b095e1d342f085630b5614342e1812f031a052c986880907fa112c5118b3c8ddf178466493ed0ddd180e2f086031516065c59b46038bc216ac2b18ca30e9a01341b393df0322180c2608a86891320cc097814b02f2122440146038c062a1a36bc12f0296593c51146038bc2065c59e85e10b56158c3a6804d06ce4f7c266819700d22cec59c8b410bc216ac2b1874d009a0d9c9ef80f7032e12bc921891510a615e4a4a86b92af22cc449c89372e9214946224191994617843018cb50f16064454586d70ddf2f240c68b368daf01a43018cc50e9a17842b185ab009a555466889570106)))) (q (q (ReplayFast.packedGroup 6 0x1341a281d1021612bc3f6837087070bf402281ff000217041a281f9220e189c51f951b0d5e05a433f815108fa12bc022804d0d1e034c6c887ed05c60dc61b88909118e130ca848b6086e30ce4b7494ad1abd0bf6022800106e2441c51f951b05f90dc602281ff047a0eec026948106431fb4180c345005235646cc836d06ce2fd49048d4685fb07fc3f68045068a00042e081f9009a00a451f8169029205440698d9717ea2d8c6ac8d8f1b3216cc0c4812b244a0db455d88ff2c5e424a164d3d5071a0af419b423d83fe01148ca80010d024a943f68681008a17041a295f90f36151c3c185510aaa0c820ffc00f03f201148ca8001009a028c0ff92a52dda15cc33d867d0d02151479241ff808a07fc0fc804d1e4a1a048f1877e83ff07e40228001220e574c51f8023007211747d1908f20f201c40194121801e08f2019c121006507e602287d321c601b41b041f59f960a9a0f9c1ff03ea07e40f941f59dfa07d47eb40c3808a01349cd83b930520eec1288f2500520b2417e80c302161c8c24c82ea8187003c022804d04a24e6c16482fd077260a41dd90e31e4a028c06184f72ce21b2c027926b05ff3ccc93040c3801e018c022804d2736028c01482510d6a19fc33d83d90552533405880c302021b2cc1d82ff2a8e0bac31c85d51ae6363c6bf85651b0d0bfe00785fb01465bb447a802e85fb0a74081967100be5312164c00f008a01349cd83bb0772094487180a30cda4c6c2629331043e020c9fc829d2ce251ec35a802f0bf619fcb76809f11e909de0078045009a094405184c527f209da15cd7690cee017c142c4f70e5d09de1dc83bb0cda17142629769010601dc1bc8383008a0ee41dd90e30cda4c6c2e297690a360e141b887350e9217ec35a84f70b8254cc8ed967083a34df498e8b0e839f0cfc5b341458baa3562036c00f2d161abc2ff867b279d00be2fd88d680030514afa80d300020ae41b084eb00521f4c022804d078e0e240e282cb0fc2360c68296091ab90006afa8145008a034ca0e910707560c041df83bb20aa41b483b802f210600047f98fc91fea07c431982c905fe218c8a681cf03a23dfc13b8285204651dc844400187565f6c0008eee805f3d1c022910720ee00bc82a83ab29f23f2cb77913d2fb63bbc7fa8ebd03e20124164806d07c20bf2180c045283a422a000c2050286105c0008301101d0b8e9b38b668597365ca2182e2828b57d4022804d04a2051427583610fa60b2c3a886c32f91051626480d32bea01140268251081e0eec0f08029028a4dc4aff850b157507861a2804502a23f3c90485d9087e05940f041b580522abc5ab81971ab105161a28045009a103c1dd8251005206d40a2817797d21cdc5ab4145808a50741dd906d068a00a40a2851906d22fd20a2d41d02ee05120dac045036a14f44904177831a05dc1b683651efe2da45aa875d265d051619c8bef17f22c3c0a28a1a8a330eec0148d011c9a2fd41b687ed1b3113ae8db836089930b2c06995f509910d86014836089930114a0e90548597011402695f5077e103c15cc3bf07720114069941d2bea00a42648d970a3a41b470e91b706060ae46ac8d4720920d8c16583131a023fd414a902289930ee402280d3283a57d405186cd0fc20c0c6ae8d4b16ce4e8c836828706ca2fe215cc029057250449ea84c889bb0114128804c89933044363818d2db9131618396e689834b3c23f44ab801e028c3c0443f95d627ccba8818087a31d443aa83a08487003c89091d311e9028e051824313810f3e136804c874f5fb4026435f86be47dc1d343cd826e27a21e5c229067640c2121c243033224f21bbc7952d5909ae2dd80292831090e4e68029043706ac0d395f727360132051c5ff014617cc0228243008a01340d5821a81470ddc4bb83cb01460114135804c814727540518029139a011402681ab035219143f080d3060646dcb0d89bd137e4c844d343cb86ee25dc4ea80a300522734022804d0356069c0d483cd225a19143f080d3236e586c1e543cd808a01340d581a7035206b41c083790797269c13e89be86ef028c01489cd13aa16bc022804d034e06a4183821f0c9619b433880d3138a1f8434a875a84d706ac0d38f2484871fdc35741bd8452406a051c045009a06ac0d3939a810f09ac0b3826b251a48240438d051a96365c1b1856b0146003ca1893a281474a346cb815101a6367cb6f92610f1e1d346c1941f26ed017602282430146404c2fa805d03dd021e1359209008a01340698695010e090c49093e1014617d41dc97671d79021e0698045009a1a54135928d2412021c1c58377077608a43bd9024810f003c135928d02a201140268fcf27aa492c8758057285a15342ad81690b8257d42838251220e06f48a18621060e10fc0438ebc84d705442e88045009a05ac13593d521d6049c2a685bf022615f4128426b808a17440a8816b241201341c58377045209ac01483bb204a0d86b6f851d1b2d09ae022804d24120e2c1bb82290ba205440b580d32382406c19f826a82d72bacb9c816b048109ae0078d9f1b2e1f6c0cb826b157e02c43219391146d034e1b08bf701a618346ca436196ca0d8406991c11b290d860c58d6a855f17aca1240d381a60abc6b54359ab2a0132069cb650ee2034c39389d3050e0e2cb6f4287801e0544aaa85d10fa6) (q (ReplayFast.packedGroup 6 0x5ec118838d0a8220320bdc0a302a2498427b810b006e0e4420093912ce2032c39a834d068a05ea17ac19905ea2c9232dc0292d4235a2136c0291ada2d9c0cc8d9683bf13dc38b865b1e4a1a8c0ef424b8b8213dcb3b935719e259c4027953301d1067e389819e809b09b402642138496084a06fc24b01bd0606125818083d3092c0f446db84961b6a237c24b08dd05ae125816a8ee3092c8b342b984960ae23b7c24b22ed01b6125806c84e7092c13942e384960b8a244c24b091101fe03f804c891f092c24743bd877a01321f2c3e50099077e12581de8a6314c402641138496044a3b5d3c100991d869ff804c86870d0c026463d8c7a0132022c0450099017e125805e8c33092c30c444184961102197c24b065d184612586108733092c1cc419f8496067a06ac24b01a902d612580b48ebf092cb45457d849615f2086c24b0219121612584848eb7092cb4d443d887a01323abca0700991d2e1258ce08e93092c8ca45958b2a013239ec24b13ad1cde12592108e6b092c8e846638cc60132396c24b1f911c9e95e804c8a7b092c29e4717a34a0132389c24b21c11c4612590968e1f092cb77470d84963f8a29bc24b0a6d071612581c48e17092c800470984965f8a382c24b23c51c0e12589f28ddf092cafc46ed84964ce2374c24b2d4d1b96125913c8dbb207c02646d78496466a36ac24b11c11b36125914e8d97092c94346c784965ce2360d75500991adeadb804c8d6b092cbad46b1aaba0132357d6f500991a2e125868a8d575a6402646a984964e52353d6c900991a8e125960a8d43092caeb469bab32013234bc24b2b211a4612594d08cf352a402646779d060132339c24b28ed199e125943c8cb7092ca04465784964e5a322c24b1175190e12588da8c67092c57a461384962baa303c24b0d6d1816351804c8c07092c87441b9837201322f4c24b22850996132804c84c7098c026426184c2013211ac235009908e611c804c846708cc026423b847601320dfc24b037d070612581c08483092c12044038d420132200c6a900990f7612586b4848f092c1234245849609121a5c6ab009906ee0dd804c84d31a9c026423784d20132118c24b0695053e118804c829b08dc026411da2764a540264073889a159c28685b5067a1e2c2e394ff2362057448887430e8210042018655120201cca0d814d029e1a442f4811d07b90b269b082c88aff0094818452b87c244d2136c3090206085413642138b822ecc26f844f042619f44fc42138b822ecc26f852b2652084a12ecf4104ba41b20fac24b03e9085e022965d070e4f8200cc019042d096e022804d19d6096c06fcc8b01bd073e0e78b5685df1d5409982ee86d7180c1b593350afe5eca301cd2f244917ceaef8d991a8e14746ca8d8f1ab2490c34a85b327cd1316b3b84f72ce2013c22a92610ae6210c2928f3285ff028c262417b89ee041c06280c1008a01347e4848f29020ee40bd85f305fd003e0078f5c80ff003c03f45ff801e190a1dec00f07790f9600783e48bfb003cada446d801e11b22f9c00f0d95076e00781da8213003c08441d3801e074a2f8c00f232d178600788d4887b003c21e45c3801e4f1a2d6c00f146d061e00781868aaf003c9e74555801e44320acc00f02b1150600785408a4b003c292439b801e0e6a2a3c00f23f1151600787568a67003c5154529801e4fda28dc00f2511146600792348a17003cbcf44c9801e50c2262c00f2ea5130e0078666896f003c9024499801e4fe222ac00f24d510fe007865a87c3003c47a4133801e04ca1ecc00f0f5d057e007815e8787003c8c04391801e492a1c2c00f24050e0e00788d886e3003c90b431f801e47ba189c00f0cad0bf600786068043003c01042e382ce582cba541c98caa0722162c045009a0bac79242738be65a0a11ec0452d350896841905f04be3d120ffc925077e1cba0f4c1e900be18220fac4b701bd0676022845483033b042b4831f00be1ca20bbc27308a9058600785c102c1058e208867282730674b478c24806707c43094023868a011409c91e30d0219fc33e81ff07764654000804d0b8260f40118a3f02c6520479d8181044a0c4c73f8e7d2671008e022919503fe00042e0983d0272478c340867d0ed225141dd845d009a00a40b48151004605dc022804d12e2520479d82c502d2054418983c3161e2d541b6972f16d1008e4a291072ba653e47e581f500460b9c0e88225144240ec8198f9d1d7600ca112c02902ed0746014944303a24e3a0fcc18d16ad074611490ac8273003c0e88511047a0114026838312e207fc1dd9481232a00042e08345307a3cec16280a303f24a943b587ed0cfa19fc11297b90aae04e44d2884d036e195a112c00f014634ec6a6836d19ea44dc5f341f981a6074411e8045009a0e0c4b881ff077652048ca80010b820d14c1e8f3b058a0bf40fc8529044a352c69d8d3f0b5e0e420e8c23d008a01341c1897103fe0eeca409195000217041a2983d1e760b1417e968b2dda034c0e882e3044a011402697691a9634ec6a285630fda0a246a68aad06da39345f342e385c6314ca62892485c70eec112d5e712050746022804d047a0e0c8ca81ff000217041a2983d12e20eeca408f3b058a0bf4b45822506e2074417143719f9e48246299695124907460ff82fd03f21a3c6c880d3008a) (ReplayFast.packedGroup 6 0x2fd45f587e517f1084eb3e8212841f00a45fa8045041d017602e824f80522fd4107c13b17d50176000961b00522fd4587819700ba29820e9c7d7056a490a02ec7f7068a2fa45ec80450452028c3a8832f091201742df85730e8e044c13b854504a217d433d83b903a501765f780452fbe017480f41df833e00a45fa80a32ce213dc085804f08aa4984b1e87f7098a4e44a4c81df089e4bd43eb88c917f5067e0148bf5049e2fec3eb8b0f0ad616bc19c8045068a2fa41078be724861d3480789110cb2240425796e9295a1a3c06987f7033e1cc2107c34517d200a45fa8b0f0ad601141818cf1041d093e0148bf5161e15ac022834517d2586c74780d3059a2fc2107c0d30002008c1668bb317e107fe0c68b5883d72d640c68bea83070e543e0863082f73df40768f4282cb1a1c12341458c4e467a05ac0c10169046606682c88127189c3b8400b8232178c00581451c2e069c2e0815102da05a401e8a3f1766024c130818101961bcc0b284792119059600580d30b8205440b4803d034e05b404982610302002c51f8bb301961bcc08c85e3028a385c84681a70b8205440b4803d02da024c13081810196007451f8bb30232178c00581451c2e05940bd4181816a16b20b2c5c102a205a4890838f1a4e02c4060816507c234920bdc10b29f25d620b2c563095e13c4a2c88bf113a572c6bc8d8d24fe341a049c1a70b8205440b4803d07220d340b68a3f176604642f1800b028a385c11886570c865bfc1c6925524661bcc846954708f2034c6938093033219a20a2c5c1008a04640a2815102d20c1c32b870f0efd05160228633028a199c2414145808a168c37481688233051408c415b808a14f42364145834e17040a8816923aa00f41dd83908233002c94e87fc818b151c21a40b582b65b4a005c4f70016041a02fc64905f9002e2e0805f0016452c36e400b80be02d400580c509ee18cc23f40c58c4e070420040b580be030406284f7034e008402086dd0cce11fa02fc0b5019a032c06084f70cda3ffc39587e900be1bdc32087530232166c0a296ff08fd05160d386dd037231442e1411989ee1d84b7f847a80bf030406286850d06017a05ac40109ee21ccb63405f8ba22a4c0d38021008211f202ed2e32ca20942019c09d021a054490385d1008a0d14a3a803302ca05ac02e80b50232094402f87230c36042c1ee80372df2451202fc34502a251d49049207021a1744022803302d6017405a81192242094402f81ef028a1cbc27e817b060e0ee479990eb030652040c08c4882f701141288029124a0ae41624145808a09441df87210e4a087c0f54119808a028c351803d0e1e0e441dd8728816b02d412886030dfa190a05ac05f2249017602280a30fe213241c58037007a387405a810a8067481c086815128ea01140b4820f00be00cc38c867b277e1bda019c10d008a0d14904815128ea01740bd81192242028c0b4831b00420ebc04e820f2ca2017c0f782bb008601f42c68029028a07ac080872522323f3c0c28f250a9a0ee401982ea83d7011439781ff07761fc480b4145821a01141a2920902a251d402e817b023244840518169063600841d7809d041e594402f81ef0576010c03e87230e42041c2328f25028a0ee4a4081eb19ea341a0f5c045290207ac9f9824f060217548104145808a3c94014982d058a444c31c827d02890aee022866700720c1c08587230445083e0868045068a48240a8947500ba05ec08c9121014605a418d80210b1e561c12880390216083c2f685f50d1a06fc0f7871d2ba1083e022834524120544a3a805d240e09440b4820f0bd6188415d431b818245fa15dc4650fee431a107c045068a48240a8947500ba094436d81be82f7181c15d876f04a10276051800f02a216fc0869121240e17440b4824307c215342ae813702fa0c8c04e89a50636083c0bd80690461083e051800f0b7e05440b4824302fa44841f09207021a3cd42a6855d026e0c8c04e809f0ba2269427e8045046610f413281030f821f14799843f0e51027627e80a307c216fc2d0809d08b20cdc13b804502063ccc107804d079e08644a192ef0f0a0e8438f82a8841f011438d87250e4658441d082a9041e1e1219bc5bf003a09de13b811304a10c8e051800f0b7e05440b4824302fa041a13bd69307b905ee4d2809f06361b1a086c1512242028c2e884f70b82498408682ff07c20304229809f134a0c8cb2f410d82a2498405184f7240e17449c896710216032c01b8391024e146c28b810d08fe143ca3184510e561cc43e186f70bd618fc22483f8821b054493080a309ee042c01b81270a2e0e441a6936b2ce2032c05893910b82481c20096c70e6a05ec041827704620e3419b810d03be6074136c0293082365a086d2f30896100411887350d4a028c2e887d30a8204343bc85c307fa09b434f81990cd22d9a34fc0290e2614349c0869f16c636640ae8d468d3f39a47288dc30d3e34ca389ce5d1c9236fc695869f8e9a56aa136c0291ad2364467c8d611ade34f4c0b8d64821b1f4c086826d0cb619a40cc8d6f1aca33e46b08a111acd19a65b08b6916be1a7c334417b8802054493084f7021600dcb6380a3272259c40658735072205ec1dd872104620e3418491c7021a249432d82f518ad05ee0a89261014613dc08591211e661a9420085c10ba2))) (q (ReplayFast.packedGroup 6 0x1b3418c41b58c9e4dd40cb87d716cd0606183818082fb05046a78d5d02fa1f8406981f900ba00cc0da41818b8a18620bec1411a9e07e4053c05d014e002a0accd5d0fc21944b0d80d28283074c0a0817300161f94130414182820eac05187510ae609dc0be944f0fd21d1c118839b2dc61d141c195390e521cbc13284010ea21fa43a380a32a72155c2a2809d289e15cc28881510ba200a493b812503020564a3286170a0505f613b8141075601340be4181824a14441f085ad00b6170a0bec19b041d013693b812524a615cc3a885bf02a217440519121001e090c1f083950ab605f4118828904760604a4e804d014606040148103079e041c4f185010106456211dd2770146003c89083e10486156c0be8289072a08c492985730ea216fc28881510ba200a4132916f0bce060c11d8103020e269430e87910956149c7b985010986020c0f385f0851316fc28885d1114a561422b8f932a8109de0a080a3073a0e120a0d21302e6002c2df8141075609841188151014600a419c819916d22d5c1aa977b2242003c04e80d302d202b412183e116ba04dc05a8233074105061309213049e16bc00e8199071a05020e9c19300b901a60518069013a06de0898b58833f05442e8916f134a1a240bf81370879056609b851b02fa0e8404f95390b425432089c199057503562ae83d121d5029e2b980a3008a01a42df8113014e021c01981b5274600cc2b59209014616bc0cb8a9b155a0d8c13b874d0de24f7c15a8a70810f028c034800105fe035404381b481ab04940db40a7a41201145ab8b67168e2d541b180a701a60dac5b4838b0fda03549d340a7a41201143fb97ab05e6268c30c80a71649002e02e83390212092c0cf800b16b22d845ab8045241216ac5b38b5502b2291c14480d30fee074c5b492430e9a0d9c48893df2f56240426982f3235e46fc5ad41d38fee01141c5808f168e0cbc9d34159808a2d9c01980d300020b34164400b82a217440e98159008a00ccaaa80010b824984170816b05be002c26e8023077e107216fc1510ba20e2c3f68751309247c424b97a10aa620120acc1d3033e092c6b38d4f0b56056408692071ac63594aea84b3089a22fc460889d12020b146b7925305be446405892a92a6e15e46b042df9a9e0ce42a696e30e7e0bd2162d1cd0f1e1b1492182eb19f105662d5850d1a9e034c0ac8d6f058a358c1708d650b025564058848d071e0b7c175d56d1a790b163c7942f117e473430092431aca0f3469e415981a6353c19c81591ac20bac39f82c50b56054419c926102364da4455890505eb4fd46b642eba4a6353c0a882eb01a60ce416242eb8b8213c4930918d23da0bacb5d830885d715e43a880a30f0608c432e83e482b3494c69e8cf319f20d8c2d580a3067247f426888bf1186219c44e888f05d6359493f93430162161c2c2844b062e089c0ac89ad18ad0bae19c89e90ab644c4162cd63143635b20e9c19f058a067c15d824b27de074c0da8277808a05440cb8ac1157e0e2c3f681e1274e2a6c9db808f156e0b3406941d3833e09dc6ab8d67241236440e98d4484ef067c13b93ef058b482415dc197156109de2d581b503a71d340cf824b02a2028c19c836724864f7c0cb8911095e2ac44808045157e5ba4a5695a90d1e034c55a86db0b8229c426086f108da2a6a0cfc19903a6092c5b08b5516ae16ac13b819f019633cc5b4878f2a0236820cfc5ab16ae2d541d582bb16d20e3c3c780cd1b422d7c25984bf033d0aee5a38b550576034c5ab834f02a20ce45b3878d14362d742e0926102360b14164c2e116bd0b162d583390d7e12fca8488bf1182232c44e8655120221f49b4851f0f565d7c1db873f07a61a3c59282f3300a120cb378b5a857744842d583ab021a481c3f48b5d16be575445f88c1113a24045b382bb0cda0c2417a905685771fa43a88b4716ae0ce43c693f50f561cfc3478f670efa1ca45ad854d092e40444f5849084ef0eac014977a83a70eac01481d303325dea125c5630ad62d820e9c1d303bf06645ab41d383a604dc88c80b121d60d344f48151072e494c127878f03322d1c5af97a90b02067e13b8b5c821301740cf801d03be092c1a28d6d057235bc1ca875126124b0c3f486b901a604640848ab082330e5408c42b9868a35b469e85ab06720ae4558925519f2587c48889012dd21a6434a82771ac50ae60cb8b58856b12bc292424b8496093c13085ab033205061d5802906722d54a7f977b12222404b748695028209de08680d28497092c130c19916cd093e0cc8b6884970e543a8930925861fa435c80d30662135c10781199c9a4f6c3398118841f066452341df868a359c0e9c19916c1067e1c6805c8213135c194405d849e09845fc81d300522fd40518045068a2fa402e8bfb0eaa0c0c0ef819f17b20dac069933f17da5ebc5f784c509ee092cb3b92f5006e04220efc0290ecd074e0148bf5161e074c0cc8bea83a70984587820f17ce00a45fa833917f216bc02e8bfb03a62fbc0ef80d30d2a15245ec819f2639074e02e8bfb041e2fe45f3802917ea0ce434c81d3068a2fa202ec05d041e2fe40148bf5161e15ac8db87ed17d209dc0698289059a29845f8827d97664794312806c84ef01740efcbf90052077a130c02917ea09845fc87e10fae034c5fd805d03bf077c3b342618052) (q (ReplayFast.packedGroup 6 0x7e004802916c601b41838c5d00662aec3b38065003d00ce004800500da0bccbd5830100520d146ac803317ea0da4b0d8d0080db0f1c02ec00900522d8c002804507720174038870b081d01761a283b9069a00240148b63000a011401197ab027e3e8c3518f25042e2fd43b3834507720d34004802900ba34041c480991b3101760048029068a35640a58b6302560d3400280451b2e0844437886d1afe20cc9c59670800b00240148b6300520024053800500ba00cc55d87d3008a01b44c286db003e019462e406d805200240368d99000a01749048d47014e00cc55d83450fa6011468094430302317417c899900ca217400f884b040e06bc220406d800a01749048345014e1f4c022838b011e38740f08181297e01b2053c00500ba1f4c0148009008a365c051851d09d60e2c3a88c4b1c3a1e443c9920903c247cc0c28347045e561c374806d0a665184128406d801200a46a38fe91ab1007e022800924120d141dc81e1003e586c1808ee70e5a520200fc0090052351c6ac8d0106c64eec1404005868a1f4c0148009008a365c19c8d590f1a052c03683010a3a36640538b63025602f46788d470e9a026417983b9060e0b441cc8c5d0562361c00f888b1042225447f80052eae20b4417883510d2216c48c827b2e76491c3de4005801200a462e8b63025617240228d9701460ce405880bb2ce21c446bf85b50d320a8405c80051ae615e424484fd0c2a15643a7872f2c861b42002c44d0ada01ac1ff96970962051c2c4846b000a39e205cc0090052030a04cc009005233c46a38b63025635640a580451b2e1e3419c809918ba116c17c8d87017205e4058967105a635fc44588ff05421cfc3bf80c38c9619ac6b9856d00d612c421040b9801200a45b18d4718ba0be4c1680451ab20ce4416882f10d2216c13d973b044e071c31786e5018502663a6814b005200240228d970f1a0ce4336931b256e1cfcb4e8d8702120c5415882b301325d5c41688351202246415087bd1afe1ae41424099805200240228d97139e272c19c80b12ce24fac6bf8d730b6a1a64150844d096223fc04c80b90a710426004802916c604ac0228d97067221b4433883311fe05e415080b12ce235fa05ec0090052029c5b1812b008a365c036851d060235640a58d01042221b44198179016202f48fa8d86814f00a4145406d8fa64ba4004802900da4dbc55d406d808a00a40048d971a8e029c0698695000235641b2827d1b0e01b40848d012886084405e81fc82130e24836406d80021d44022802300da189c1dc983307de3874a40939102c9029e00480291ab2351c1b280452c360cbca21818118ba2d8c80e82f907724062007c11902e90026004834500120504053805d071a0ce46b68d3d003a16bc5ac8113001e0d341ca8d6f303604bc9738d671222027448096eb01a5003e00480a700ba05045ac8113014643b4007855d1ace04bc96287d3021104be0048141014e017400e8d6d071a35bcc0d82b8814f00240a0818d068a2d62026d6ff090500bec0d8d6c80171b64285942080130024005814103fd0026004804d014e002c0be818d008a586c19787f72b5e2d1a004c04d014e00bc3fb8009083a0112004c045005e05f4005804d0fee029c0b9812f069a0ee41d481d10e164c6ca9686a903ba0024b13937c825f011429b8a2120e100be02680a70fee0114005817d19e206d4017812f03a20c1c33683c70e161ca414f952c83a3011436686e520e20ee43bf412f805e013405387f7081e0112017c17d0016013467881b5014e1fdc022868f005e199c0e8812f20e20ee4148912c825f1fdc7928044805f1fdc0228307263604bc87183c72dfe1a8c385802f2a5a1b5c14e967126f9074619c8c6118be5784a2b85af27cd04be3fb8045060e19b410f83c705223c92053c04d001605f409780a6836b0d941b68d4c825f1fdc022814b031a01a4b0d8b470d4208a41b4937d16ce4ba41088b55030221b40978b25106605e496880b12ce207a2053c04d008a002c0be818d00d2586c5a3832f0452586c5a387f7008a4ba45aa81810c124b44592406996ce1f5c5b4404d809a4df4005404d800217040698045001605f402680a7036a0efc0118bb300d2011412e818d2be506d6053804d2dbe002c1e38303031a41c45b4837316a9029e022804d2dbe00042e080d3001605f41dc83bb00462ecc2078069adfe120c225818d16ce2da45af85af2ab10136000804502fa002c0b987ed25d201340348389083a07440e2902480d3173c2e080d318961694109818d16ce2d545af869506ca0b3486485610afa092a026c0d300161f849d6400b814601740da800b014e00cc143838b06c1002e11881b500ba05040228b591ada0134034809d240e043406a8d67001635946b187d33036494c0cf8d610c2a0ebc40696af2739067e25c819f0236561c0dbca010f91067e226883f0d1e106a026c141008a01745ac856b1ada06d4890815102fa028c19c80d30fc2286c0058d631e6a49d41f080b5046601340cf41b5828206d402281b680d301140a0805d1ada023c034981b001506d60a081b700ba05f405180a724121f4c0da8751242a0e2c8f987910f2650440f08347041e065c55f8aad0fc2034cb0d85450a32074c54d420f8fa61d440518b6716aa1f84069961b0a8a14645a381d3a8c2) (ReplayFast.packedGroup 6 0x6041c692072622028c2ff807f1b322d8c6c78d7f1b0e351c6cb878b0a1a159c378815d19ae31741fe8d730af21eca0e5cb6916ba2d7c66e8b5480ff01fc0e597a51b2d072e3f4807f000207343f78b630316072c5fa41cd839a0a920e9cb6303a3062c5fa41cd8fd201fc00097a50397513c6ac833d004d01fe1d5807f022506be1a0833b1ab9044e2e981132ef501fe000813b035e098403f83952af901fe0cc807e836f0cf469d407f835e174c09d8001014617fc0e581ad26220ba4125920716ae2d7c19e95d5118224049fa95a90e7e059cabe977900fd06be2e9813b0002028c2ff81cb035a092c9039253036e0eacb7087e9289e06645b08b5f035e575430a8729117e49b45ad41cb8276000498881c783322d720dbccf30277064c09d41af835e06d62d28591036300040b641af833e06b405181af04d2100c2a283712c220004051819303320ec40b3810702162c3c03f82150ed506be0c080010d420f2c0ef41ad80020dd20cfc45d030200040c287d3004a002c02295cf079256e418381e903ea0cbc2518c55067e08a46a592d118bd002e0c287d30002028c5ac8d6d0ea2002c6b2818d17d6513c6a7833f033e358427e8615075e4a6408391270d5d06160c28001008a573c3f883c9060e07d41979104830b2d642b1800101461d443f4800b1aca5754460865502ce067c08d8d6106b64da20c0cb47030234040c291c119f106160c08d010c1a062c5ec41818302066467c4181800201146748bd9222648240a88d0526224f545a38cfd0ad6060406987e1285e230448094ad19ee18442ec8332830333a45ec9113000212520bec75322d905ee0d682ee82f31f641af4173aec204f20adc0450cf1051e2428044828309441e7413f8d96011209ed39b046d04be189816c816b0f5405a412d8b2247a208cc0a3272216b2087c26f0d464e6a086cb19169e2c3204ec5b72535026602780e681030204775809d1d65020604c80808213062c5db40c3812e06ac0738133056d02f637782628177057c19a40b98c165f0a05ac4b121a1022e208808a814f0c7c3e840a183e20c24492409d81e23aa204cc0f502f502060408f7c811f162c2af40878b7e5bb2038c7392c0901b623b8ed680cb040c7b7405d8eba0bc2019c3712df9008e5c38a4d03362e6200fd68d1bf5007658d81991869003e60181991621002e3f4800a80131d449844001801200a40008b62800b52246b44001801200a40028bf5000258ca002c029001200046b48b631a6a0024000800504da0024014800f019a361c06580b1000200143e98b6302a24b6cc048d47003a043404e8d7f1b1e007c6b984fd0462198c1d7802307f64e7200ec0090052000400e8d68801f00140148009000235a4007801da912034a007c0090052481c6c3809d1b1e04346bf800f2232157400287d316c6041c08184fd036235cc2c881b6801f0024000826d000b003c00291191f9e000401480091ad204dc32d8d47069a0ce41db8875239a08c40148009000235a41ca8d9729fe3662002c00f001200a40008d69000a481c6c383390162032c680801d1a8e196c1ab83b710ea22748e694271b3200cca278d5880670c2c118401d801200a40008d69019634040588005240e361c1c692531ab2510c9e48d990f1e0ed2007c009005200046b48005240e361c04e8d8f021a35fc5b18339003a356400780b1019634041a8801f1ae613f4085808318ba008c17d83b71a8e21d4929889d239a509c6cc4023801200a468080011ad22d8c16182f7061252f49dd8fea803f159c2d8856507aa4aa409e881d0a3d003e0148009000235a46cb801d1ab200149038d87013a363c0868d7f16c6273c4e59119020e040c09b84fd0362351c6b9859100e622846cc86b92a1900160148009000235a48908b6302a20ce40698005003a35646cb800f1a020d4400f92db1a8e196c09683b710ee21e44808825270635fc17092611b0e046c35f80231f9e00cc18481e7277640143e190028067002401496bb020635cc03180a08047002401480011ad2001400e8d5916c6054400f92db1a8e04b400783391a020d4432d83b710f2034c6cb887712024e0c6bf92610236043c1708d870d7e195443a884f2242273c4e580a301620304ba4828d051e0f8462e822d045607340e58d8f2d76159c2d991dd0e821d0c28f83db1ae5007e01480090002003c6808005003a034c6cc87fd071e1af406686f32119003e0148009000235a40028d97003a356406980a30672032c6798e4d2ada07948b88d99069a351c973852d122231744808529270608cc05a8d7e800b034c0148009000235a419c8d9704620e3492a865b1a020d7c0078d9880030024022801f000a0efc01183bb00020c8412e40018066007c00085c1068a00141df80450046034c1dd80290012365c05183392dfe120c2d1861308a61d9c0b482cb0e1a1ba4ab290ef07c21fb42f94033803e00042e08345000a0efc022802301a60eec00480a3005205440f093d51f9e05a426e82cb007a124a00fc7f7000b002401483451ab2007c5fa800506020da41b28d011a8e0c0c361400580ba0014838401f803e002401483451ab2017400280450146056c90481e11a024e9c6a3401f808a0d1400f80010b820024014805d16c600143b3815103c243ac9ea854d02d2021c093803d1e49))))) (q (q (q (ReplayFast.packedGroup 6 0x45e026800107820d340f48227008a1f4c1118927028e0e2414b8381070e0dec2338a751502296c5418a73067e052c08b9242828f0114032c00101bd01360228001009a188410681ce809b07a400083c1052201140f081e900020f041488045009a07a400083c1050a051c0328289864a1cac069406583d200041e08289008a0a4434581470fee0192144c0450e060de43224255a042095482e42879dde050c82a4285800207f4022816726ba17040ab859f0b321694384810e84a740841298f42850317040b6941902aa02f213ed2e3249244fa13dcaf302d909de01c96c684df1734a834201832e066c595405f8a9e145402f41fb9d8e08040fd41d5a3460922024c6fb1e9100ae01584170092202c0ea401d803a3072136cbc1177109a60ab85c10aa9099630f916a82d30c4c0b442618b82120a12ec00b01a5096e3c586930c550966000826e84a304cc178401f803e306210dc5bb0052172c34d816d0b3e169411b96cd005216ec34d816d0b3e086cb42860d06264f6412c82510206016c02c80570b76448c01485cb2e1e15dc8e283a501a649bc2af87550ec61d9411189272afa320c6428b2b18f631f463295e12b7d0946014821b0b7605b4128909102a614a40b9425989fe042c027810684a35c542dd802921221a6c12485ed02da054c2a5929d224609448e287691e46049a128c5bb0d36152c2e5802902da167c2d28237212209242fd96051406098cb42821b06264f6430691232e1e15dc1d280d32266011c0998755142d093e1a6972f006108de11b967b02ed091e0d381ab023d090e580846083bf077c7a142418bfa5704010423f83162fc211dd70f0002028c1e180132cea16dc89181712c0250ec8e0823b0bfe15bc00591832e4a047424f914109321a747d883a50eda55f211dc23b0c1a2faa11dc23f0476359211fcb590ade35b411f8d632356590211fc00b01a612f4b878d6e84772d6435984e92c8108c62f6824682df2c040b740338726055c11f8032840b063c0cd8bbc83f707ec1028ebe845f0cf46a8422d9cde3a1c12c8e74845700049ae42298b3e23e4189421780020092109ce6f1d0e097c74c4211813e0082103c58d0b3e081c107c00102dd081e28885172bd107fe73e8e6f04a63a1a0fec04503d7002cb5f41e98002011408781e58002059a0efd05d04b23f1a026c5bb03be1182017c68b005e01320f0c5c126ba077ea0c815504810776340919e839f5b340e041cd91f202120dec16726ba00dc189419f8c4e00f40e0416b8d161b1c8cc824080e716e47ba400baf4a002a017c8450e69002e039802f008a00042e881dd02a2077c0b58001005e07740ef8045001606043fb819f032e2d5c0e781bc833f0004a218d591b2e0cfc2bf4185a8023562043c6a302cd01ce00580eb0ecd01a63918176805f01cc01797a51ad100be00580eb0225002e03981cd00d2021c3e981e117d6002c2f293d3005e35a2005c07300d235b40f08beb010e1f4c0e68001014649c42ff93111ad200946b38d630016606a043c18503ca01a40e680730002021c6b787ef1ad207a46b3819f2cc2358a0f4c07300d207340438d6f0fde35a400080a30bfe07aa043c06900e6021c6b481e917d601a403981fe83d306140f2818100d207340398001071a481c9888d3d1aca3fc46b1418580d2073403981852e2a35a20c2c06900e6353c0f581e500d207340398001014617fc98892071ace092c6b18d65030a57546b782c5117d07960398069010e35a40e681e524aa07aa0f2c07300d2079469e80871ad2073400080a31a9e2d642b581e117d617fc9888e3719e6393417484af1ade0d349b941e180e601a40f041e580e601a40e6926517d60786043815983fe35a2043d715039901a602280010fee0f241838069010e28b406f8fb6810f000402281f51f6d01a600087f707920c1c1e2804500d257341c481f5065e04f2034c001039a488401281e10fee0f2418383c50506011418181592d1228b40f4818101be01a46cb8d7f27761a643cf84a31cf63fd47fc86d50ede021a034c6d3031a01a20acc0010fee0f249108303004a07841e28045039e0ea40f281591ab1079619f873283c300043fb83c9060e0114aaa93e304b6037c350813c83bf48040ef41cdaf4a07320b5c16b02cd073655d80731562073453081dd030200049048aad280e2b045238abf0c9e1bc44a88a7083bf48240a880452e620df41d985d90c21077600096b2839b01cc558937b23822aea0e5c0970e6904ee6c5833d1aa901ce1d58073022601ccbd2807fb05e2aea039c13b00e65e94b12407380e601fa0aec18b17f504ee039813a8157064c587407faf4a2fd2039c07f0002028c0a885ff2622481c0ae807304960ba412787df03961e2c0e68d531aaa12cc87c8da10d9202ac69d41cd80fe481c039824f03961e2c3ef8001014617fc98882e9049605441aa81c703322d7c25997a91b4206041cb8b548397098403940aba81a0602039c07f00e65e946cc4073839605740008283240e4c4405185ff02a21744bd28d591396273c5b18d8f1afe361c1aa878f089a365c0398d470eaa04dca069119030202c405586c928e635cc48a857911465c0c2af41cb80fe1f4c938982482bb01fcb8a815d242660920aec00124aa06041c69207262201fc0ae819903950576b8a800124aa) (ReplayFast.packedGroup 6 0x18346a34069820607f40f280cb019a52f403489fd124d01a600c860d02ce0c84034800503e61ff40db918d21ca4d840ba41b780320bac69e81b71a9501a6034810a81430064050424785f62d52122c18d16d907f66388019164e319412281fd18de5c3c6398577048e352494f929d24f6319c63484e918d61aec25e88e718d9091e0fe97a518dd09160ca8a7283fb00646328199164d073e123907c837306e405f413f822204fa096c01929e1009e2df82f0804b44540a040058032001412e4019803209140e791c1004a5a240fe8027021101d609682f08003000403a428180020a0212ac00104a909ee000827a817f000405f4171800205c20b7c00102dd08de0008236845b000411641ff800207fa19bc0011ce104be000812e8067000401941bd800206f2034c00100d1043e000810e83c300040f0412d800204b219ac001141902ee00080ba810f000404342e380020b8a199c0011ca50cc60009090865f0004355432d80020dda0e4c00103910ca600085fe864f0004b4243258002123a191c0010a610c860008854863f0004af8431b8002126a18cc0010ed50c5e0008342862b000431e40a9800202a2183c0010a5d0c0e00087568603000450142ff8002483a17cc001102d0bde0008594802f000400b42f580021c9a08ec00102390bc6000941882e700040b942ef8002287a175c00112d90936000824c8507000414142e980025faa170c0012e490b7e00086b085a7000435342d1800253b2166c0012c2d0b2e00083b085930004abe42c7800239da0adc00102b50b1600083c2858300048e442bb8002460a15cc00121690ade000905a856b00047c342b38002418a158c0011d0d0a860009058853f0004853429d80023a12147c00120bd0a36000905c851700047ab428780023aaa142c0011e0109d60008f3e84df0004772426d80023c6211ec001066907e6000832c83eb000475a41e780023bda0cec0011d11061600090b881bf000478240458002419a013c001008a0dec18380de804b00040228027030a00940ce8001008a00647db419d847a07d2013c0190002067402281e7067e009a0f3c1f917d200040ce826d008a482412e86950fc22d5c0cb8aaf2aaa4c448908c5503fa079c80a426d800208f20cecb67031a067212fc00104bd06760008045033a0064b669527110906761368001033909b60fe800126222fe20a2c001028a252c33e867f1ce207fc2d3425fae121bba0a5c14b1ddd091e000905d04be3d0a109c0010425045e4b78116848b00041e2423f9dbe410211ec0192a4d089e229962c844b118c941826c827b000409e420d80023eda101c68107b907ee0008c9483ef104468441e9800241820efc00126210756000846e839f00041e441c58002077a0dfc0a305f9017e2a8805e82d7164c2cf815702d505de08486610cda06fa0b6c0012d99024601b809082cf07ec763816703ee3b0a0b3c20305810576398847f130237f20a3c21507bd04c684581311e99045e08b90868137026c0ea413f824e615401f931e822f422c37d908c821300040bb4029821204fc0b3823b00510426b87956d02ba051cab6816704760424014c5bb014600a4182816d022e1264b5b4167aada0a920a3d56d028e062c5fc4147a4de15dcab682a5253e49ec274952504ba193412d823e827f49bcb87857704ba2c945b48b67027e291c94f927b16b613a4326825b16bd04feab693a4823f097408f87dd0fc6367a08fd071238a0eb403fc001004d01361d5811300fd001602687e70009012609f80490052047a024c049027f1cf408bc0290b765b3405fc1672e6605b205cc6030489012601485bb2f4a02e405f96bf02ce5064b348048817f00a40bb40b982ee188c0ee40918ae65dda026cd6d0fc235a2025cd4f067e35b2024d391091d00e601c8f09217a105c860403980723c1c20c90be80731054266401980320004142823d02ed006618381f1009a07a40008285008a0f0408b86910416006413a8297053204fc8e0807701060124022804d0d220a140008225009600e412f8f1701723cb2025c001008a01343488285044a041c7bf8ff50096034c27b91410c1e41da024c0eb048e1be4192822500923d1c7bf8ff5211202440259497108e206c05f8487037a140209fc001078207a400c829907020a5c1bd804d022e082c0228691050a3e941128167231a04fc0a3825d00931bec0249062828f3dfc7a3904901de2b341638ff48093097c024413f8002011412e869520c23dfc7a38ff520920cfc07782c7158500e67f68f790172418200cc04503d200640e28116803307a40268117007200041e08327008a17a42f68019027d045e000828502ed0136000828502ee0114000804d060e1d6a026c001009a045c1e0804503d2040c381837d012e04fc2f681cf052e051c1bf86710381073e0228223039d051e0a381172382042c3fb850100020f0402281e902061c0c1bc837d0ec61dd40b382832aae09ba0a3c001078207a408b8103008a1c0c193935c822f045c2338001008a0a145238fa5028608347724117808a07a40a3811700020f041428247012e1c0c1be90cd01ca25ec2e6840d05061d8c3ba85e0828f00041e081e9052e119c02282851f4a051c523820d82860a1c0a5c25f1d51051e00083c1008a07a414b8467050a3e9452381431dc9)) (q (ReplayFast.packedGroup 6 0xe2e233804c82ff16ec1188109000e05fc0e0c6230c4a07020bfc0a308c2067c0a9800702fe08c42cf81570b7616943068155009a04f42e5823708ce036c08486810146151c2bb915686e708d42a340b781d60dfc16482e7016e00c47bd423183ca05b4b4f915902da16ec31681c19f6202fa0cfc15702aa0794192816d033e07041188258851f153409988e2840308041b9819516590816164838e830f08141c540df81be061a0d7c6fb051d000622180010045012e0d7804a875713f401143a9869e0cfc1a3427d8d6609f21d2c09103990e8e0c482a286870424af6813c854b01ec011404d86860a941a1860d00990e862df81b0873f1014011439b832610020fec69503f90e662ba8022872f0a6c09e4395a53a183492c80e48727173c62785210c0a0dc40a6855e812b1cac33982588033006404a415d80320572100c0190401012e00c804a871f0064a77401d80320072127c019049d05be00c816e87170064949401f8032007a1c4c0192dc1035600c80d4870f00644404139803204e21aec01906b90e1600c838e808f006402342258032089205bc019016d0e0e00c96908703006470d4031803200c21bfc01912e90df600c897c86f70064a6c4379803252aa1bbc01928d90dd600c8a0a86e7006463f430980320c221b6c0191ac50dae00c8c1886d300646fd4367803235921b2c01917150d8e00c8c1a86c30064702435f803238321adc0191c110d5e00c8c5686ab00645c4434f80322e3a1a3c01916ed0d1600c8dcc8687006455843418032359a19cc0191ad10cce00c8b58865300643fe432180320e9217dc01907410bae00c8d1a85b300645a642cd8032307a15cc01918390a8e00c8c0884d70064611424780322faa122c019073d090e00c83a2845f00646b7421f83e2454c76041d3864e12020c9c22b0b26167c2cc85a502b25bfc09e815f82ae1c220acd6ff021105362bc97c68227085c199409f8042057c0a6809e816b471405a815903a6064c0cc811303be2d72089cbef0b820bc408941d382b2471405a8d7f0b820bc46ac8d97067a01fa0acd1c5016a0134051821f02b20ca40e94159a38a087c05a815903a507ce1ea907882b3087c8e28d8f02b2361c05a804d000a09740f989e9019a22b42ad88f1064e129c2568d97095e1ae4942421f82b2471405a804d000a09740c981990996087c5b095091182195458781f316bd087e0518329161d086e2b1928e82b3056412e84b5090e471405a804d001600145b1818b17ea365c349807f067a35640d292551b32349cab5878b2f7907f61a081e882b302d40cc8193238a001412e8159036216442df81fd16ce092c491942f16d22304c04890127062d5a0fec0b50326097425a91c5000a2fe45f989232a122fec46292eb11e21ae4245415982a2055c089d7e100fd02d600c800b238a001412e80a31ad2044c0ac8beb03be0ca46b18d67049650bc460865503e6359405a81e502364da439f801902a209746b18d6d124635bc96d85790ea21df491e8671061102d600280230a020b3405a41f3864e07948f3811b2602008a0acc019238a05620e4c58b036106de2218022835b4924011418f889e4c1c011418786661c9400040ad84b2128409e40238016034c0fe81b7030e183400c80ad0045061e0c78b14815b02b40c3818f0df206945f64187803206b40c3818f015a07f46058b79039233cc10d81f28393061c5bc81fd032a2b420d6c1ad015a061c0e481d516f107260db81fc835b07f4056970f1ae6063c0e44187815a061c0fe81ad0332066c52641ad831e2fb405181fd035a06de0f9970f015906b60d6860d1ae506b619481df03fa2e4c5cb8b9b0ac60cf450d41a599e61e541ca82eb1ed65584160418f83fa064c0568187ae1e35ca056c0ad03fa063c0c38d72831f02b40db81fc830f2e740c5860d185902b60c7818704d602b20c7cd7303fa06645ad418783fa1f640d687dd2f4a38ca056c0ad0b763dd40d2822f048a090c0fe821f16f22c545c9833d1976063c0c384e9149909160fe929d17da0a8c121d52503f908be30680ac834b02b40fe8b9b0316183461540ad848607f411781fd1ae6002c0c981991736069458a80d306aa02b40ef8b92848735cc0fe8199173508ee20586e0843f5e9406941fd803235820f9c1991ae5079e19e9227270507260cc8b14836f06645ce41a59baa06645bc4187830e38a40d2860d184d069600c8def03162e520c3c0191bde06645ca40df8e421c8c06f4185846604f206fc2b901be10540c2417582e605b409e416782a2061a08ec21f052a04f2034c8f90b3206c2007c0190612006408e8069001e2ffc1228db0801f01a408e800f023a062ca71411d83fa16ec94f929d02ce018c08e817500325c3c12182c882eb006494e929f1b522db42b68daf2f4a00646d583d51a92193426381c911190476359856f034a13fc08e416783ca05d40b3417f80321a7410d41758476496a0b3c069253e059c94e82c5059a11840ab831302da010c0948175062a0b220bacb5503fa0bec0ba806b031630020bac1e70682062c60241678032277c4a0818b12bd01a60fe8069048e04a600c8d3c80d3006403483272242079479991e70c1a018c08d81df02a2059c6da8db11b5636b45b6856b09660014aea82d9117e04a429f889d0c6a05fa0b3cb550332) (q (ReplayFast.packedGroup 6 0x17e417640df915e128412c40b983be07940a88461000a0ca404f80c12242069c05681b10b7e5bc401e851b07224b8c06686f3005606d477c8009017209241c680df0cea07bc0838223022e04040ae4107843219c433240df8652037c3bf40b9865222bc11c82fb0efe03548ec40adad7e02e4098409f82a206c42df81e5023205440da838505a245c4230832903ca0014193912103be067c04f8037020500ae0a88461064e077c01589e9019a481c7b5855b095a0ca405689a9020d046601e8118820f0544230800503be002408182cb042a0d0a056c2990dc602b2015c02b0197032c08381af835e040a0e0c15108c2077caa8800880570544230800503be00ac004810b0106002c194857b2101067eb5f840e8057054423081c1004613f419481b10b7e00140f281df01d6002405182cb03e2020c08180c1038600f497189e50412146c1c881c9033e0b0c8438ef51ff600ac83c41c983ca070401184fd0012020c0e1803d02a211840028329059627940d885bf2de21bcc03a894b022e034a0e1c103001244840ef8109027a0d0caf5912713f60e340f741c182a211840ef8411001614020d7c151036216fc0f28037020204620cfc37d048505ee77980f31f05049e2b9812680f7008c03d82c482eb0a8c0c6834482b30ddc15c413982ae08f201cc039036d04be097813906b904fe0a881e5006e0aea097c31d06a60d72048c09103d1049614881da80db173c036411f834e17040b6812e822b0a0400b4113864e11f207cd073082e41ea074c573231e0f8206fd2ff07b102ce14280b3056901fe194807e816703d4076828a811f16742cb85a50e6d023622280228093002c046808f03d20ba41c08049011a07a404782e90e9606645d04049811a0122047c159011b0234043813c811b03a4046808f000218940ee408f811a252c047808d01be02cc07c82b1058e0ca412f806d8f2a055c03640f9811a5afa06fc08d011e01fc059c4f52d7d0236074808f011a03e427e80b309fe008c10b820d2282037a07cc1050ce61cba046c0e9011e1c940008193011903a6047810b0d021c8c382408f84de023c02640b388ea1c8c39284ef09e6044c01140958f7e0ca2048c1af0565023e07c8274811b041404a86250405003e07a80fb04d9002600781e5001200dc04680a300d20a0c048800b0652173c3a888f9045239140de82bb011e04442168782811f5a7c0848623068501e6005832880d305d400781e5001200dc04680a3190e042434090e30a8e01a41c38283074901a6007800903ca321c08490e3014605d434085470506024403c85bf00d20b1203cc00f00120794643810921c605d434080a30016497418d86ac80cb08e411a80b6801f00240f28037014605d418482830eaa0244183800f011e01e403280e7012e044408a97f529320afc14b8250811f07342cc81c880cb0a0c0f280370146041c03c842b08760b1409f808f017d003e0ba81e52f360e34ab6925301660e12004c00f061205d4004810303ca5e6c1c680b28013003c07485cd020607940048175012e02cc14b82f10b1a16fc184925b05ba0b6c4bd83d70abe1de405a400981d2040c0468009019e1d9a004c10302ea025c07485cd011a0794032812506120a0c178833505ae0b543aa85bf2de2496c4bd83d72c56157c00280090ef2194c08f835682e70424b06813c824b0c64b43976a81d303a404687670216003c08181b5014607940ba8309012e02cc2c182bf0eaa4acc092810902da31e41284125816a0486392832881d3040c0f282f10b7e17040ba925b272203a40a786e903d60422050c1030146124c0e0400f801e040c04681e5023605d414b80b305e216fc2e080650472028413195a100160014af595dd22fa5bb48da821f0046316462d92f718b90286007808d021205b40e180a122b1019603281cb021102ce38182de8143040c2f58ed1124e0d5c592819918b9003e081808d014607940058175012e0284084816d2d3e070c090800f07c202fcb788591066a1dfc2c1801e814305d4046800b000a0b2408181e5129605cc00381250506028411585c10b3216940ab967b0b060e3c959832906de077c10240a18d02252cb5f95eb2bba1ab48be96ed21c60ca43a887830a9a0284b0290e5029e02ca050d5e706ae5f94050417382ea1a0408180970016023405181e50242003c1f08021062602fc08a822b0b220cd4356858321c6007e9598328801f003c003810300b200440bd8013000e0794170918c801f001c0f2810300ae016c02c8013066a0b9c007804d05ca0de40238751086a049a007c00b066a040c05180070026133c193800f0456067c18c82d322b1003e0818059066a0b9c05180070026133c018800f0592023400f812d01a61a4c80680a3000e004c08184cf224e05ca118c0a303831a743b3417f86660ce40c682468207040c1c5408d88c208c4084817f0b76028c0f280370626013c18a808d075a07041a1408d88ea09c494e808c875b237c27f808c862b041c2ef8575011905fe230859f033e055c2dd85cb0b4a08c411b813d02aa18340f2817f062a0eb41d7810b253a13fc1a143af827a013423380e10b06139cab78342862b0c5414b838a875b08c4084861b027a11842cf819f02ae16ec2e585a5046e0e3c760832705a60d5c1648309005231621c7ca3d0526) (ReplayFast.packedGroup 6 0xdcc18140ff8082047c00982bb24b60814291806501a6452c31681a7189e181418684d501fe3bac2a38228861b01dc0264065823e079492d82050c5a0104125811f00260194200825901321b0427982bb03be313c13682ef81420392032c5230802452c12c86c1023e004c020862d034e0b8415d810303be08a403b820b028e01c4032854685ab0b540ba414b800a43ac00c965502960ca2160c1c105f907be3c181d50abd057620f8535084504fe0f88008826f0d3c0c4826a826b00dc11440dd85de05d40ae830d21d604d409b811102a2039c06e822b036a04fc01e82c10bee07bc18c800923260e2411043198bde0d0a177c15d061a43ac09a811106163f3c07380dd0d6a00f418c4195832a0bba186c30d02bb04f401e90eb02220572186c1df21d604d409b811100323f3c04b80e7027e038c01e838f021200243408221043a0e248be4195861a0652187ceeb016603b4139c30f005905060d3827302810b56199833d16cd06de8b782d4817702ec0db430d8e0e0c3c1869028862b3d847f090cb116a4312183c0a30a220f8407482a50eca088a01cc0a30a221d4407440018072000211fc3070b7a08fa183c5bd02250bee7c88f8d0df63e3a018c24500621bd489942bf857e040a176c71f093a0942143d3990abd07d60f5804c81ef03dc07e8f1681e30a1c07881f485b33a9c0788eb0806b00d403382d9067a2e9435f8b5285b30d9435f82d8847f079435980f5807e02fa076c0f501d900e60db803909aa0b7411f42eb8306008a05dc4d501750b9e01181b70442069497142df8c6e058a16ec34d061e0c7c0ba42db8e4213cc06a42d78b760e642ef42d58b0612920fcc8f9011506560fc817582ea06546ac417585aa05d493e825b2f4a034c12a970f1aae354c6aa8d5d097a357a16ac2d502ea49f412d97a501a60954b878d531aaa3574c058d5e85ab05d40ca8d59054716ec08c419596ae0664151417596ae06540ba8b570c1a0e8a151cb57032e0a8a169c19700310b460ca801882eb2d5c6ac819702e9041608286b2824b0dc409242cb89e6034a044c8f90abe02240ed42a38032063415142558b7615dc12a85de82eb0d1c00c81748593100406942c7818e040a161c19b00310ace01b807700410ac612d86b30bbe120423e8399069600fc125428d8a2203a2145c17d073e008a142c0f91ee9021647c808481d703acc1b408981d60222141c0eb0a0909460758250810b03ac042427181d6141a070c0eb01c1038e07580e2821703ac4ee40e581d60392026c10b009907ae0f5804c83d307a4026426f87560132041c083009909b627b804c84b713d4026425789be013212ac4e9009901f603e804c819f033c026407780ee0132063c0c700990326064804c8033006402641e786a2079a0a5c39d029508a62cc8228827704ec1b3408f8b22023a10dc5ab0435089e2e0822684a71f5412d4033865a00ca04dc32b013505ae2cc816a81131044044425188221422127c41107e5092e20883f8849310441fa4023888e008a11ec3eb0045087e26c8022842f138c01142158862008a104c433004508161f1802284070f9c01141eb89e2008a0f4c4e50045076e214802283ab109c01141cd884a008a0e5c66f0045072633580228107020c01141c787d2008a0e1c3ed0045070632e8022837710e401141af886e008a0d2c5710045067e20480228307101c011417d8af2008a0aec1510575052e2e7818281871d640614131864a0c8a092c1a9024902ee05d8f0e8233008c891804c820f19c40114105804613ec026410189f2008a012c9b9004903e6276802281eb03d475680f11d6d03d607a80fb1e3503b67c48f5b01da3c22040c081020a0132022cf4d04ae011206fc25305190356002820c819b110c01180cd01aa03e477540d58826106477440cd8886008c83d8eed082a41d2065c14b0091007600e8377174e062c1af40c188ea5aba05dd0d7082e434205cc33b009102b612a907c813f13840114069846a04f2015c24f025d006600581e5005600640d28cf300d21ad40874069801200ac05c8019034a33cc0a881b10b7e077c0dd806901be22bcbb54069817200ac00c8151036216fc0ef80cd016233cc2d48461000a01a40a3810b095e027c05d818080d3002405c81e502a206c42df81a7007a0e440158019034a0334058925319e616a423081df020e03543bf91851c3215ec28092e3015a01a4b50905080d314041c18069219d02b6002809f84ba060405688bf113a027c86d81c706d902e6015801919e6077c05c81a5063102ee12e8d87067235fc96c8d9681730754b5f86b5028100ae01581c0815b092c2eb409f86ce06645af406981a60d8435f82ea80570c9c88c855b035e129a00cc0cb001600ac0a881b10b7e118400281e503be0ca404f80cd0de601a400483430212070c30d95a1010604042bd834900324342034c09f019a1bcc0a88461065207940d885bf03be00f405c89e500d222bc2508075822e0972034c1a703ca00f41c8809f017220f406089e503be05442308005065202b40d885bf2de2033437981b525fe05f4034838d00ea0ef40dd830880d3054423081e5034e00f41c880b906520bec18280688173077c0f2815108c20ca404f80c12242069c0d885bf2de200f428d83910b1a06d42e880b901760bec06f877f01aa)))) (q (q (ReplayFast.packedGroup 6 0x4403480a30a8e053400281f10376518c28881f929921ddc74e4061802204f40f8803105260204029808b03750086009803100de05340058005000e07c400880691f5e0fec1fb85110382072401081a90a8e0bf43a280610eee15a474e826480c306a40f880111cda07bc0c2828e8043004c018806f07f63ebc0058005000e0044a5c836f0ec61da40518cd3030a0a340404013801600140038031002200ec01f80b7021203041b7872101b5002e003803100de00440348013007602dc084813d03f6053c010820300161ab2010c0210142027412740218aee07c427985dd01a6058c3bb823b133a12ec09d4013806201bc009807307ed004e0ea8577002201a4018806f000e07c405185470b96070417e85150abe06ecb87813d0466053c2e1828f0266090c023922c800f024401082a70062001c0378a25055a00240088221007602641f8801300c1001e008803100de024401082a7144a0ab41198007018e04240f2803f07c25684a31824b03e901c61f88168800f024401086b7000e00c40dd82ff02ea041c03d400780220424062809100421adc1538233055a00c40378071049e518c1258007080200fc2ac863b01a6058cac387d109aa0644023906880e300c40488021055a0a9c1198a250b7e1acc0b881b103ca0b140098071009e03fa003c24f04964a0400380e0818b024401082ad01ba0792010c0910042010600880690182004409e81ab006201bc01d946304960fec144805f035e100416b8289007601bc00280410a8e0ca411485cf0f822332010c0c1007616fc008818500d2028c00980c5004103262a38266818b0154028803100de028c1d0859901890306008813d00620a5c0404091802200c404880b78076029e09e8293010102460d4803100de00441f8813d052602440b4805301010246008803100de0fc40c281a9001207641f0806080eb0dc4053406f8c4a187c1444031802201bc1048215006204f402cc38f016d00c601885bb0662004402e82f12c2a04f2018c05d00de00c410b84750c4a00441a1403180de0824064803108ea09c43928215002201d409e809701c6016405b4075800a5952018c06f042a082400880e700620a4c05b403181ce06ac119806f0412004410a8091046a088403a807f03860324312829102ce18a417c803102f501fe0d5812480eb039c0378209042a00440488221052a0c5c03f80c9039a002c13884ad01ea189419480748123004418b80910192002c1384091802201fc03780c9027e039c0a7831701ae03040ba8215042e034c06c807b012103660378011062e032409f80e701ae08cc0d582990201035e002820903860424b2a8725068501fe037821500220824064813f00fe0884100407f80de081406480d704e200441048215027e039c0a7807f000a07341498291095a168400f965481af01bc102823d038e039c09f80c9042a073410480110df208d4119814f00fe06ac00285bf0212004c392802101b217c4b2a963701ae0a5c112831480ff001414a829b044201fc38f965480ff05d413886eb00f601fa080c167030d03d62d1858f2712083a073c0110279036eac3801e81b304f4149965481a30e3c09e40c980de07a410480110032032415f813c819301bc10a8209002202da03dc07b06ad02de1108008814304243128342813f11cc2df824881371dcc19e817e80f70cf462f40718b46054c120406f80ba189423a83f702e2093a030c0f503c90176008810880835c2c1a480d2806303443d1802380de04da008c0410056452c9648031000a004401596e5034e010431683f125c6004c1fb81a52296081c02e95dd28d62864238867d00e2008c04d819f054a01842568081057a09c409c801902ea091403d409b86260842011c071034a286433e946b2bba0b140d2819f054a015c011800505e206c413d81750b320544aa7837f00f7007c0ca4071802601c4249807b046101c6a3595dd05520aac0ec81d706260af40ad914680bb0044201802b25c618b402083f7034a0fc48a58207034e0b140d882a50b320194081403180564b8c316804107ee172c0d283f12296069c19882c503ca09f491f82a52e0e040c02c8306802318b4020802b07ee4b8c00881052296004412c80a1034e010431683f100564b8c00983f7034a081c04f80e7018e03240cf805700b24b2412c809700320b9c111826f01a601c417881b10062173c04d81a100b9027e050810280e3034c19480708027004c09181688023028401592e30c5a01041fb81a507e2452c10381a704b202dc008860d0206172c01592e30c5a01041fb81a5040e069c8c7809f06e6039204fc19f013e036c0db82390a8d0046009819f0202045c2e6801104620bc40da81030602051c8c740118022146c0a880d9029504060e580230202085c08bc1e501ff0aec081815105dd02de01592e3034e0b12050c02b25c618b402083f72296069c03d402b80560792038c6f3022d01962a3918e8057019408f80130c5a01041f8914b040e496c291820505c20aec0ef81b5064e166407f847500e20ac403b82c704b2040c0028303231e00ac1bf801f20e101c600982bb05c201c42cc81b503be004c12c81030b06463c05b80a1028f0dfc01582e4816f069c1b9839480e3077c0d3820b028e013c114825900e20c64b318373016d0c660d382512daa) (q (ReplayFast.packedGroup 6 0x1a2057c2db01a500ee01d80d2812b1be404a401b8df2006a013c02702e9029e37c8e9a814b1be414140a18df2050204ec6f904e1026e1cd80d2811f1be4047409984d205d204bc17701a5024e37c81dc81231be4157408b861602f2044c6f92d7d021e37c877080ff0c2c098407b8df21d7a03ac6f90e9101c637c930480db0bc40ba40678df2342a032c30b0b05016e37c86ec80af1be4af5404d86b205d2025c30b0c25010e18586f480731c84069403582ae05d200fc6f9065100561858242801b00d40188003003e03e401c800d002a010c302845104c1005601a803106960ba2006c015001a03aa021c01f0aee007c71c8039003e176c2a3822b026a079201ecf8501de3d3201cc0090072028c01e801f0c1a136c2e580350006042409e834b0c0a151c021804b012e0a3492d80e08097012c0ba4043806a00f408486050696151c09e801f0aee5c3c26d84f30b96170401889b700860bdc0b4819103b258dc8c7816f24760ab2025c2f9009a062416a403d834e007c01a803104560ba40f2816d06260d2c302810300ae016c92d8547223d007e001801f043e028c0f2804b007a08ac0a9800900ca03fa025c13d0146007c01a803100960ba4140800900ca041c02c4065854a06f2025c5c1006a00c417482f106625852020c00303be039201cc035074d00be1d38174803f000c00f80350b8200c40208251089e120c302834b0b9a079401b80eb002a10340288547086a02fa00fc0b5006a170419881e5036a0bc401880030082094422784830b9a048401782ed0072007c00481b902e500be2e0800305f20bc40ef802e808300d4018840105d100d601a810904b2170411585a302aa055c0578696806b17040018065006a00142e58041027a08b411585a502bd0106306814502ae09dc0254035800601942e080a3006a0104306846105e2012c0aa825f037a0c9404994cc808301940208121010e04f4116806d04bd01061068627008101962798725000a04541064053867e008a025c04902ea02e419f826b03120ea2023c7d3238a001201ac1e503c2043a001c003006708ac0aa85c105e20b8c19240038012028c03380330012000c163811f01a20882019c03500620ba4302834b0456054c2cc859f036a07942e082f1046e0024051816d062601dc025402f813605d2001c003005e014a001c00900e207c4019802f006a04f40a781090032096c002845d00ca04840c8804704863d840018fe080e3028c033c077037901960178033021204f432f851305ea186c051854700ce173c2ab807f00c9019e01780330212186c01a813d05ea028c12b826d03d648ec4e49493085e0a5416f837100cb1ddc3ba821d11f206f2019c02f0066014e31081a7006a00c4004822b02da079417482190b3e16640a983130c0a012e081812700c900ce2e0802f0456167c2cc85a502ae08da017c03504da096c019802f027a035419485cf0b8205ac11686ed021100be3488049006600d413685c1005e05140ab804a805f17040178258806700d412d800504da07ac03386210b8200cc04982df00a60964109837b012a44ac0b281570c86083a019c69100921884025800502ae00cc0a283290089019e033810880df100402e4069838a252c06f40678c360b6c0ee813c80bb017423f40618b82044a029c04501260832026c30b2fc2091a020c1dd002d00ee39097010212064c008403581460024026830d0379000e05280028037170400d81e5064e0ac200dc1ad0c1a034c003803109aa006c05884a9021a019c77581ad007603ac018805f0b8200d431281d2806b005401d80c90495006e06981ad09aa183400380310022014c00d80410d9e512c12580e5007600fc01a82b4803700540d4801b001a06acb8b80eb1eee3c747b68f911ee2068c75c40538c4a187c1ca82fa8083034c0d684d50c1a172c018805f000e014c010c5c109524a04227854f00b6102cb8b82fd012e055411381610e761e440208175025e008202fc5c10c0a09fa029c60d000e039401880d3035a135415a8053007600fc01aceb904f200d40ba4053847e092a020c5a7096e1f041904021a12a0a7c188903480273bac13980b2800f00c400880070016004c01d80b71d81004e018800b000e01bc008814d00e2004c2e585cf059e20ec00280a300a600843b68329065e0fec0c2852a802700c4005806f002201a402080130146017a009c031002201a4038806100de053447c801280c301bc051854680270184003803100e201bc0a681f10026157c045818280c30044005800700822494038803100de05340f880690ab615740288649061206fc0d0813d01860ab2020c03100e201bc003801100ea17dc0f1813d03e2053402080532c4206a40304075806201bc00381f1029a01c400880690352151c03a805305fa07b428a855f030a04ca03ac55b0a9e191c00940718062002c0038011014e3b02030c677022201c2020c0110a2e19dc09e402186921cbc06940138abe02240ed955b07ee033c254400b802600c4037801100d2028c00585110a2a092c160400b801600140088007006201bc009806100f60dbc3b494b900d2028c2a3813d046600841258cd301d20202010c03100de004c01080a3002201a403d800700160184002836f038207241028329008201d203dc03100de001c005801300c2) (ReplayFast.packedGroup 5 0x2d72007c00106d1003625a825c8017131c12e400780022fba002c00104ba02240fe400380020d540c6836a80030034039800100660034001800500161704003832708fa00441cb803c80170084005802f000f00cc00080070035002e010801f0ea200ac00080330016003400180250dce1bac2e081e5009a0c9c11589b308fa167c1a58011007e0e5c0a68017001e03b402c82dd002600b416c4017807e00cc00881df0002002c00180172ab623e408e8305050d00960008033001a001c97287d0804300cc0564001806600040564017821606bc0424001801a000c000801709aa03dc0c78040802f00340018f43002e03bc7be401780060034005907b000241fc38097591d2600cc02e86050696028c02081df00410006019800d00ba0d2c0518035002e007c00081e5006e06f4115805100aa167c1c94017806a005a000c001004a0792000c035000a00cc005800d0006004403d80bb003e00bc000402580160034013817d05160bac0124027804e003401c803f049618943e38090804f009c0fb8038804f000c26a80a30ae60fbc288803500ce00cc005800d0006017c2a3877d012a00bc1138027051a010c1874039801600340664035801a01ca017c7c3003d006e0068060801f02cc00780f08017002caa1800b002f00140068003210203f47a6400b8036005c01a800b0b82000c017803909aa0a1201cc0930006003401c402f806a005c00580930036000c006802f007309347be869101e63baa017c0170036002c017800d0006135ca0080a88037005c01580350016024c0ff801a8057172c2e7801e803700d400b861b0016023c04385c1005e0034001805b044e054400d818f09aa01a200dc00301c2013c029804880170034005813d00560182005c5c1002e00bc006832708fa00e4005801b00ca0202005c039001a1704193847d006a005c017801f0076002c04086370dd601c201dc2630b820cc403f4039801a1704193847d07a600d434787d3002e192c0018063037613540ae888f11de1c5201ac00d00ba00bc0068259009626ca00bc02f007602841658005001a026c04c82c92556022c00b402f805e0034037802f006a00e404b4035806a0b2c06a80750596001402240ad801a01ba050c2cb000a0034022806e813302bc16440758d464982017c075005d01ee006801104c611fa03ac0ad00ea024c00184d5001a11fc102946300060034065808101f619cc7a386ff1e9101d605082590c3601d403d81ff066e0262056c00d005e3a4c74880b7049a02b40d3862100ea01ec04c40b7805e00340e780938c36024a058c6f90dbd01be03780d2804b1be401240698df2))) (q (ReplayFast.packedGroup 4 0x76003800b0f62004c051800900f206240014009a4fa01140044013800e0d8c019801f059a00bc01c82b88023091c00e87b100f202d2003c01300220b440038012801311840f2800902aa054c1594015806a0054014819b305d00a601a80150032005e00b819903a1005e0558b62802b5c3c05a80350fa60bcc00a818100960cf4020803d002d00563068035002a00a400880078316001a00ac0350c1a5c3c025833d180e005201ac035009a0ce40cb8332809b00d419c8019048e06341994035816a00d43068246806b1f4c026812906665c3c11780130b7606240278255006a0d9a026c3330256004c2dd82f3060a0d5c0268341009e079403581b2809f062408c404d86665c3c117801300720d9c00ec18904a9003e87b808c8007420400c80a300120794041807d00ee046c18984610362027c2df800f003a05641ea8002803b086c00e400f86be07cc007404b8b7601b200ac01505410126058825c8003097400080a6808b097400080a480870974000809c8083079c12e403f84a6097201ec17904b900ee300825c807312f412e4037a4a2097201ad78b04b900ce491825c805f239c12e402d8a860972015c92b04b9009e12e800100ad00969c1825c80432bbc12e401f8d76097200dc69304b9005e0008d84802700041b640118002) (q (ReplayFast.packedGroup 3 0xc169833280075c3c0bf400186660004306833905a6000602380110002000c2dd82a30046002402783628013001c01682a2800700040088773000e000c1b180330599000e003801b0f6201e400484af00860034001800a801b06341b0400b800e1e2c2da801b02fa113401f803b0c96225447f84690f4a0f4c39f800e8013001c3d88079031a0d84006801f21ba437c01380488003001c00887b1001600240098079000204b47878143002a4282009c0070022004c135835b0042228c48a80370095004e003856d0b6a1e2c009812b06ce001c2e3844d004200ac44f853b101205242304009802200741ba80090259) (ReplayFast.packedGroup 2 0x50002000c3068006800b00145b34007800a2fe2000c18b00010016002927d0005001600185bb00da00040018005006211840008007004a23fc3c6833d0b6a052400382b7053a067422f82748007000400b800100060064306982e80070b0c000c003000208ba001d70f0672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36083 : (runProg 6 (evenMask 217) (s36083,get4 s36083 0) p36083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [17, 30] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h70 h76 h78 h88 h90 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z7526,(R u1 Z3 1)⟩,⟨Z1004,Z4568,Z1004,Z1004⟩,⟨(R u43 Z1801 43),Z5249,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),Z5767,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z3633,(R (R Z7677 u24 24) u88 88),Z183⟩,⟨Z1164,(R Z4797 u126 126),Z1164,Z1164⟩,⟨(R Z1993 u70 70),Z5378,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2714 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,⟨(R (R Z1439 u26 26) u60 60),Z4897,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨Z2096,(R (R Z5516 u26 26) u90 90),Z2096,Z2096⟩,⟨Z2845,Z6850,Z2845,Z2845⟩⟩,⟨⟨(R Z773 u80 80),(R Z4308 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1603,(R Z5008 u76 76),Z1603,Z1603⟩,⟨(R u45 Z2306 45),(R (R Z5628 u26 26) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3101 124),(R (R Z7115 u24 24) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R (R Z7572 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),Z4636,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1862,Z5273,Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z5789,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z257,Z3683,Z7758,Z257⟩,⟨Z1193,Z4816,Z1193,Z1193⟩,⟨Z2038,Z5427,Z2038,Z2038⟩,⟨Z2764,Z6554,Z2764,Z2764⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3992,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1500,(R (R Z4935 u76 76) u126 126),Z1500,Z1500⟩,⟨Z2178,Z5550,Z2178,Z2178⟩,⟨Z2877,(R Z6898 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4354,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1620,(R Z5032 u76 76),Z1620,Z1620⟩,⟨(R u109 Z2325 109),Z5653,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3173,(R (R Z7234 u24 24) u88 88),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,Z7618,(R u65 Z71 65)⟩,⟨Z1089,(R Z4735 u76 76),Z1089,Z1089⟩,⟨Z1885,Z5309,Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z5831,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,Z3759,Z7803,Z328⟩,⟨Z1306,(R (R Z4837 u26 26) u90 90),Z1306,Z1306⟩,⟨Z2058,Z5449,Z2058,Z2058⟩,⟨Z2801,(R (R Z6781 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z579,(R Z4074 u76 76),Z579,Z579⟩,⟨Z1534,(R Z4962 u76 76),Z1534,Z1534⟩,⟨(R u43 Z2224 43),(R (R Z5590 u26 26) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2952,(R (R (R Z6974 u24 24) u70 70) u88 88),Z2952,Z2952⟩⟩,⟨⟨Z932,(R (R Z4430 u26 26) u90 90),Z932,Z932⟩,⟨(R (R Z1672 u80 80) u88 88),Z5207,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5698,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3241,(R (R Z7425 u24 24) u88 88),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z139,Z3579,(R (R Z7656 u24 24) u88 88),Z139⟩,⟨Z1126,(R (R Z4771 u26 26) u90 90),Z1126,Z1126⟩,⟨Z1955,(R (R Z5351 u26 26) u90 90),Z1955,Z1955⟩,⟨(R u124 Z2665 124),Z5859,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z348,Z3818,Z7850,Z348⟩,⟨Z1395,Z4863,Z1395,Z1395⟩,⟨Z2080,Z5483,Z2080,Z2080⟩,⟨Z2828,Z6814,Z2828,Z2828⟩⟩,⟨⟨(R u109 Z664 109),Z4208,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1582,(R (R (R Z4985 u26 26) u76 76) u90 90),Z1582,Z1582⟩,⟨Z2242,(R (R Z5608 u26 26) u90 90),Z2242,Z2242⟩,⟨(R u124 Z3082 124),(R Z7015 u70 70),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z979,Z4476,Z979,Z979⟩,⟨Z1756,Z5229,Z1756,Z1756⟩,⟨(R Z2484 u80 80),(R Z5736 u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3278,Z7467,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3340,Z7532,(R u65 Z20 65)⟩,⟨Z1017,Z4576,Z1017,Z1017⟩,⟨(R u107 Z1819 107),Z5258,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R Z5772 u126 126),Z2522,Z2522⟩⟩,⟨⟨Z190,Z3641,(R (R Z7682 u24 24) u88 88),Z190⟩,⟨Z1168,Z4801,Z1168,Z1168⟩,⟨Z2003,Z5399,Z2003,Z2003⟩,⟨(R u113 Z2725 113),(R (R Z6459 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3878,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z4921 u76 76),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2100,Z5521,Z2100,Z2100⟩,⟨Z2852,Z6857,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4320 u26 26) u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1607,(R Z5013 u76 76),Z1607,Z1607⟩,⟨(R u45 Z2312 45),(R (R Z5634 u26 26) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,Z7146,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,Z7587,(R u1 Z38 1)⟩,⟨Z1044,Z4676,Z1044,Z1044⟩,⟨Z1867,Z5281,Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z5797,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z3708,Z7772,Z270⟩,⟨(R Z1197 u88 88),(R Z4824 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2046,(R (R Z5434 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2776,(R (R (R Z6719 u24 24) u70 70) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z512,Z4012,Z512,Z512⟩,⟨Z1507,(R Z4941 u76 76),Z1507,Z1507⟩,⟨Z2202,(R Z5570 u126 126),Z2202,Z2202⟩,⟨(R Z2888 u88 88),(R Z6938 u70 70),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4372 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1624,(R (R Z5045 u76 76) u126 126),Z1624,Z1624⟩,⟨Z2329,Z5663,Z2329,Z2329⟩,⟨Z3181,(R (R Z7399 u24 24) u88 88),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R (R Z7639 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1094,(R Z4739 u76 76),Z1094,Z1094⟩,⟨Z1889,Z5328,Z1889,Z1889⟩,⟨Z2626,Z5838,Z2626,Z2626⟩⟩,⟨⟨Z333,Z3763,Z7814,Z333⟩,⟨Z1365,Z4842,Z1365,Z1365⟩,⟨Z2062,Z5457,Z2062,Z2062⟩,⟨Z2807,Z6789,Z2807,Z2807⟩⟩,⟨⟨Z618,(R Z4088 u76 76),Z618,Z618⟩,⟨(R u78 Z1559 78),(R Z4967 u76 76),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2228 107),(R (R Z5594 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R (R Z6979 u24 24) u70 70) u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z941,(R (R Z4444 u26 26) u90 90),Z941,Z941⟩,⟨(R (R Z1677 u80 80) u88 88),Z5211,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5709,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3258,(R (R Z7429 u24 24) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z160,Z3591,(R (R Z7661 u24 24) u88 88),Z160⟩,⟨(R (R Z1142 u70 70) u88 88),Z4780,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1964,Z5355,Z1964,Z1964⟩,⟨(R u124 Z2669 124),(R Z5868 u126 126),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z352,Z3825,Z352,Z352⟩,⟨Z1408,Z4868,Z1408,Z1408⟩,⟨Z2084,Z5493,Z2084,Z2084⟩,⟨Z2832,(R (R Z6822 u24 24) u88 88),Z2832,Z2832⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4220,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1586,(R (R (R Z4990 u26 26) u76 76) u90 90),Z1586,Z1586⟩,⟨(R u43 Z2247 43),(R (R Z5612 u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3089 124),(R Z7033 u70 70),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z984,Z4500,Z984,Z984⟩,⟨Z1771,(R (R Z5236 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z5746,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u124 Z3295 124),Z7493,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z7558,(R u65 Z24 65)⟩,⟨Z1024,Z4592,Z1024,Z1024⟩,⟨Z1837,Z5263,Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R Z5777 u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,Z7701,(R u1 Z195 1)⟩,⟨Z1185,Z4806,Z1185,Z1185⟩,⟨Z2018,(R Z5413 u126 126),Z2018,Z2018⟩,⟨Z2742,(R (R Z6470 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z4925 u76 76),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5532,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2864 u24 24),Z6875,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z786 16),Z4336,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1612,(R Z5020 u76 76),Z1612,Z1612⟩,⟨(R u109 Z2316 109),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3143 109),Z7160,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z7604,(R u1 Z43 1)⟩,⟨Z1070,Z4696,Z1070,Z1070⟩,⟨Z1875,(R Z5290 u126 126),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z5810,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3719,Z7777,Z300⟩,⟨Z1266,(R (R Z4828 u26 26) u90 90),Z1266,Z1266⟩,⟨Z2050,(R (R Z5438 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2783,Z6735,Z2783,Z2783⟩⟩,⟨⟨(R u107 Z551 107),(R Z4044 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1515,(R Z4952 u76 76),Z1515,Z1515⟩,⟨Z2206,Z5577,Z2206,Z2206⟩,⟨(R Z2892 u88 88),(R (R (R Z6959 u24 24) u70 70) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z904 u26 26),Z4388,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u16 Z1637 16),(R (R Z5052 u76 76) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 Z2334 45),Z5667,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z7408,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R (R Z7646 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1102,(R Z4744 u76 76),Z1102,Z1102⟩,⟨(R u109 Z1924 109),Z5339,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2650 u60 60),(R Z5845 u126 126),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z340,Z3793,Z7822,Z340⟩,⟨Z1383,Z4850,Z1383,Z1383⟩,⟨Z2066,Z5463,Z2066,Z2066⟩,⟨Z2817,Z6796,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4108 u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1574,(R Z4974 u76 76),Z1574,Z1574⟩,⟨(R u107 Z2233 107),(R (R Z5599 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6998 u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z958,(R (R Z4452 u26 26) u90 90),Z958,Z958⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5217,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5715 u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3263,(R (R Z7433 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z165,Z3610,(R (R Z7666 u24 24) u88 88),Z165⟩,⟨(R Z1146 u70 70),(R (R Z4786 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1975,(R Z5361 u126 126),Z1975,Z1975⟩,⟨(R u124 Z2674 124),(R (R (R Z6056 u24 24) u70 70) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z357,Z3829,Z357,Z357⟩,⟨Z1412,(R Z4874 u126 126),Z1412,Z1412⟩,⟨Z2088,(R Z5504 u126 126),Z2088,Z2088⟩,⟨Z2836,(R (R Z6826 u24 24) u88 88),Z2836,Z2836⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4246 u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1590,(R Z4997 u76 76),Z1590,Z1590⟩,⟨(R u107 Z2270 107),(R (R Z5617 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3093 124),Z7089,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z989,Z4520,Z989,Z989⟩,⟨Z1775,(R (R Z5240 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z5756,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3299,(R (R Z7506 u24 24) u88 88),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,(R (R Z7568 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1031,(R Z4616 u126 126),Z1031,Z1031⟩,⟨Z1856,Z5269,Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z5782,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,Z7711,(R u65 Z233 65)⟩,⟨Z1189,Z4812,Z1189,Z1189⟩,⟨Z2026,Z5419,Z2026,Z2026⟩,⟨Z2754,(R (R Z6478 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨Z1494,(R Z4930 u76 76),Z1494,Z1494⟩,⟨Z2155,Z5544,Z2155,Z2155⟩,⟨Z2868,(R Z6892 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z796 16),Z4349,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1616,(R Z5024 u76 76),Z1616,Z1616⟩,⟨(R u109 Z2321 109),(R (R Z5646 u26 26) u90 90),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3151 109),(R (R Z7215 u24 24) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z7609,(R u65 Z64 65)⟩,⟨Z1077,(R Z4714 u126 126),Z1077,Z1077⟩,⟨Z1879,Z5303,Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z5819,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z315,Z3737,Z7786,Z315⟩,⟨(R Z1301 u90 90),(R (R Z4832 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2054,Z5443,Z2054,Z2054⟩,⟨Z2787,Z6742,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z558 107),(R Z4064 u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1519,(R Z4957 u76 76),Z1519,Z1519⟩,⟨(R u43 Z2216 43),(R Z5586 u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),(R Z6967 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z921,(R Z4416 u126 126),Z921,Z921⟩,⟨Z1652,Z5197,Z1652,Z1652⟩,⟨(R u109 Z2357 109),Z5682,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3235,Z7415,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R (R Z7652 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1112,(R Z4750 u76 76),Z1112,Z1112⟩,⟨(R u109 Z1936 109),(R (R Z5344 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2659 124),Z5853,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z344,Z3800,Z7837,Z344⟩,⟨Z1391,Z4855,Z1391,Z1391⟩,⟨Z2076,Z5477,Z2076,Z2076⟩,⟨Z2821,Z6805,Z2821,Z2821⟩⟩,⟨⟨(R u109 Z657 109),Z4196,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1578,(R (R (R Z4981 u26 26) u76 76) u90 90),Z1578,Z1578⟩,⟨(R u107 Z2238 107),(R (R Z5603 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),(R Z7005 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z968,(R (R Z4466 u26 26) u90 90),Z968,Z968⟩,⟨Z1744,(R (R Z5222 u26 26) u90 90),Z1744,Z1744⟩,⟨Z2475,Z5727,Z2475,Z2475⟩,⟨Z3268,Z7454,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z174,Z3616,(R (R Z7672 u24 24) u88 88),Z174⟩,⟨Z1160,Z4791,Z1160,Z1160⟩,⟨Z1986,Z5372,Z1986,Z1986⟩,⟨(R u49 Z2694 49),Z6317,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3861,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1421,Z4885,Z1421,Z1421⟩,⟨Z2092,(R (R Z5511 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2840,Z6843,Z2840,Z2840⟩⟩,⟨⟨Z750,(R (R Z4264 u26 26) u90 90),Z750,Z750⟩,⟨Z1599,(R Z5003 u76 76),Z1599,Z1599⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z5624 u26 26) u90 90),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3097 124),(R (R Z7109 u24 24) u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z997,(R Z4548 u126 126),Z997,Z997⟩,⟨Z1781,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2513 113),Z5761,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3309 124),(R (R Z7510 u24 24) u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,Z7528,(R u1 Z4 1)⟩,⟨Z1005,Z4570,Z1005,Z1005⟩,⟨(R u43 Z1802 43),Z5253,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),Z5768,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,Z3635,(R (R Z7678 u24 24) u88 88),Z186⟩,⟨Z1165,Z4798,Z1165,Z1165⟩,⟨(R Z1994 u70 70),(R Z5380 u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2718 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3875,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u124 Z1446 124),(R Z4899 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2097,(R (R Z5517 u26 26) u90 90),Z2097,Z2097⟩,⟨Z2846,Z6851,Z2846,Z2846⟩⟩,⟨⟨(R Z774 u80 80),Z4314,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1604,(R (R Z5010 u76 76) u126 126),Z1604,Z1604⟩,⟨(R u45 Z2307 45),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3102 124),(R (R Z7116 u24 24) u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R (R Z7574 u24 24) u88 88),Z35⟩,⟨(R Z1040 u88 88),(R Z4644 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1863,(R Z5275 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z5791,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z3684,Z7763,Z263⟩,⟨Z1194,Z4819,Z1194,Z1194⟩,⟨Z2041,(R (R Z5431 u26 26) u90 90),Z2041,Z2041⟩,⟨Z2770,Z6558,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4000 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1501,(R Z4936 u76 76),Z1501,Z1501⟩,⟨Z2196,Z5555,Z2196,Z2196⟩,⟨Z2878,(R Z6933 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4356,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1621,(R (R Z5034 u76 76) u126 126),Z1621,Z1621⟩,⟨(R u109 Z2326 109),Z5658,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,(R (R Z7237 u24 24) u88 88),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3498,Z7627,(R Z87 u70 70)⟩,⟨Z1090,(R Z4736 u76 76),Z1090,Z1090⟩,⟨Z1886,(R Z5312 u126 126),Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R Z5833 u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,Z3760,Z7809,Z329⟩,⟨Z1360,Z4838,Z1360,Z1360⟩,⟨Z2059,(R Z5452 u126 126),Z2059,Z2059⟩,⟨Z2803,Z6783,Z2803,Z2803⟩⟩,⟨⟨(R u16 Z582 16),(R Z4076 u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1547,(R (R Z4964 u76 76) u126 126),Z1547,Z1547⟩,⟨(R u43 Z2225 43),(R (R Z5591 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2963,(R (R (R Z6976 u24 24) u70 70) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4432 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1673 u88 88),Z5208,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5700 u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3246,(R (R Z7426 u24 24) u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3581,(R (R Z7657 u24 24) u88 88),Z141⟩,⟨Z1128,Z4772,Z1128,Z1128⟩,⟨Z1956,Z5352,Z1956,Z1956⟩,⟨Z2666,(R Z5862 u126 126),Z2666,Z2666⟩⟩,⟨⟨Z349,Z3820,Z349,Z349⟩,⟨Z1397,Z4864,Z1397,Z1397⟩,⟨Z2081,Z5484,Z2081,Z2081⟩,⟨Z2829,(R (R Z6819 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u78 Z703 78),Z4212,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1583,(R (R (R Z4986 u26 26) u76 76) u90 90),Z1583,Z1583⟩,⟨(R u43 Z2243 43),(R (R Z5609 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3083 124),(R Z7021 u70 70),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z980,Z4484,Z980,Z980⟩,⟨Z1768,(R Z5233 u126 126),Z1768,Z1768⟩,⟨(R Z2485 u80 80),Z5737,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3279,Z7480,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7536,(R u65 Z21 65)⟩,⟨Z1018,(R Z4582 u126 126),Z1018,Z1018⟩,⟨(R u107 Z1827 107),Z5259,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),Z5773,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3652,(R (R Z7684 u24 24) u88 88),(R Z191 u76 76)⟩,⟨(R Z1169 u24 24),Z4802,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2006,Z5408,Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3879,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1466,(R Z4922 u76 76),Z1466,Z1466⟩,⟨Z2101,Z5522,Z2101,Z2101⟩,⟨Z2854,Z6858,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z783 16),Z4322,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1608,(R Z5014 u76 76),Z1608,Z1608⟩,⟨(R u109 Z2313 109),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3108 45),Z7149,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z7597,(R u1 Z39 1)⟩,⟨Z1056,Z4680,Z1056,Z1056⟩,⟨Z1870,(R Z5283 u126 126),Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z5798,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3710,Z7773,(R Z271 u14 14)⟩,⟨(R Z1198 u88 88),Z4825,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2047,(R (R Z5435 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2779,(R Z6722 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z519 43),Z4020,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1509,(R Z4942 u76 76),Z1509,Z1509⟩,⟨Z2203,Z5572,Z2203,Z2203⟩,⟨(R Z2889 u88 88),(R Z6942 u70 70),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4376,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,(R Z5047 u76 76),Z1625,Z1625⟩,⟨(R u45 Z2330 45),Z5664,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3182,Z7401,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3512,(R (R Z7643 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z1095,(R Z4741 u76 76),Z1095,Z1095⟩,⟨Z1890,Z5329,Z1890,Z1890⟩,⟨Z2628,Z5839,Z2628,Z2628⟩⟩,⟨⟨Z334,Z3764,Z7816,Z334⟩,⟨Z1371,Z4844,Z1371,Z1371⟩,⟨Z2063,Z5459,Z2063,Z2063⟩,⟨Z2809,Z6790,Z2809,Z2809⟩⟩,⟨⟨(R u45 Z634 45),(R Z4092 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z4968 u76 76),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2229 107),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3015 43),(R (R (R Z6980 u24 24) u70 70) u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z953,(R (R Z4449 u26 26) u90 90),Z953,Z953⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5213,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5710,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3260,(R (R Z7430 u24 24) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,Z3594,(R (R Z7662 u24 24) u88 88),Z161⟩,⟨(R Z1143 u88 88),(R Z4782 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z5356,Z1967,Z1967⟩,⟨(R u124 Z2671 124),(R Z5871 u126 126),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,⟨Z1409,Z4869,Z1409,Z1409⟩,⟨Z2085,Z5494,Z2085,Z2085⟩,⟨Z2833,(R (R Z6823 u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4224,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1587,(R Z4991 u76 76),Z1587,Z1587⟩,⟨(R u43 Z2249 43),(R (R Z5613 u26 26) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3090 124),(R (R Z7070 u24 24) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z985,(R Z4508 u126 126),Z985,Z985⟩,⟨Z1772,(R (R Z5237 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z5748 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3296 124),(R (R Z7502 u24 24) u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z7561,(R u65 Z25 65)⟩,⟨Z1025,Z4596,Z1025,Z1025⟩,⟨Z1849,(R Z5266 u126 126),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z5778,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3658,Z7704,(R u1 Z200 1)⟩,⟨Z1186,Z4808,Z1186,Z1186⟩,⟨Z2020,Z5414,Z2020,Z2020⟩,⟨Z2748,(R (R Z6472 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1477,(R Z4927 u76 76),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5537,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2865 u24 24),Z6878,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u16 Z787 16),Z4338,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1613,(R Z5021 u76 76),Z1613,Z1613⟩,⟨(R u109 Z2317 109),(R (R Z5642 u26 26) u90 90),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3145 109),(R (R Z7190 u24 24) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z7605,(R u1 Z44 1)⟩,⟨Z1071,(R Z4702 u126 126),Z1071,Z1071⟩,⟨Z1876,(R Z5296 u126 126),Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R Z5812 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,Z3722,Z7779,Z308⟩,⟨Z1267,(R (R Z4829 u26 26) u90 90),Z1267,Z1267⟩,⟨Z2051,(R (R Z5439 u26 26) u90 90),Z2051,Z2051⟩,⟨(R Z2784 u126 126),(R (R Z6736 u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4048,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1516,(R (R (R Z4953 u26 26) u76 76) u90 90),Z1516,Z1516⟩,⟨(R u43 Z2210 43),(R Z5579 u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u49 Z2902 49),(R Z6962 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z906,Z4392,Z906,Z906⟩,⟨(R u16 Z1641 16),(R Z5053 u76 76),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u45 Z2335 45),Z5668,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3220,Z7410,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R (R Z7647 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1103,(R Z4746 u76 76),Z1103,Z1103⟩,⟨(R u109 Z1925 109),(R (R Z5340 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,Z5846,Z2651,Z2651⟩⟩,⟨⟨Z341,Z3794,Z7827,Z341⟩,⟨Z1385,Z4851,Z1385,Z1385⟩,⟨Z2067,Z5473,Z2067,Z2067⟩,⟨Z2818,Z6797,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4116 u76 76) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(R (R Z4977 u76 76) u126 126),Z1575,Z1575⟩,⟨(R u107 Z2234 107),(R (R Z5600 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7001 u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z959,(R (R Z4454 u26 26) u90 90),Z959,Z959⟩,⟨Z1731,Z5218,Z1731,Z1731⟩,⟨Z2435,Z5716,Z2435,Z2435⟩,⟨Z3264,Z7444,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z166,Z3613,(R (R Z7667 u24 24) u88 88),Z166⟩,⟨(R (R Z1147 u70 70) u88 88),Z4787,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1980,Z5362,Z1980,Z1980⟩,⟨Z2677,(R (R Z6124 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u16 Z358 16),Z3830,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1413,Z4876,Z1413,Z1413⟩,⟨Z2089,Z5505,Z2089,Z2089⟩,⟨Z2837,(R (R Z6827 u24 24) u88 88),Z2837,Z2837⟩⟩,⟨⟨Z724,(R Z4248 u126 126),Z724,Z724⟩,⟨Z1591,(R (R Z5000 u76 76) u126 126),Z1591,Z1591⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5620 u26 26) u90 90),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3094 124),Z7094,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z991,Z4524,Z991,Z991⟩,⟨Z1778,(R (R Z5241 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2510 113),Z5757,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3300,(R (R Z7507 u24 24) u88 88),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3388,(R (R Z7569 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z1035,Z4620,Z1035,Z1035⟩,⟨Z1858,Z5270,Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R Z5784 u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3677,Z7744,(R u65 Z237 65)⟩,⟨Z1190,(R (R Z4813 u26 26) u90 90),Z1190,Z1190⟩,⟨Z2029,Z5420,Z2029,Z2029⟩,⟨Z2755,(R (R Z6484 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z459,(R Z3976 u76 76),Z459,Z459⟩,⟨Z1496,(R Z4931 u76 76),Z1496,Z1496⟩,⟨Z2175,Z5546,Z2175,Z2175⟩,⟨Z2869,(R Z6893 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z797 16),Z4350,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1617,(R (R Z5027 u76 76) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2322 109),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3153 u126 126),Z7217,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7610,(R u65 Z65 65)⟩,⟨Z1078,(R Z4716 u126 126),Z1078,Z1078⟩,⟨Z1882,(R Z5305 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z5821 u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z318,Z3739,Z7790,Z318⟩,⟨(R Z1302 u90 90),(R (R Z4833 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2055,Z5445,Z2055,Z2055⟩,⟨Z2795,Z6751,Z2795,Z2795⟩⟩,⟨⟨(R Z559 u76 76),(R Z4068 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1521,(R Z4958 u76 76),Z1521,Z1521⟩,⟨(R u43 Z2217 43),(R (R Z5587 u26 26) u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z6971 u24 24) u70 70) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z922,Z4420,Z922,Z922⟩,⟨Z1655,Z5198,Z1655,Z1655⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5685 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3236,Z7419,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R (R Z7653 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1113,Z4768,Z1113,Z1113⟩,⟨Z1939,(R (R Z5346 u26 26) u90 90),Z1939,Z1939⟩,⟨Z2661,(R Z5855 u126 126),Z2661,Z2661⟩⟩,⟨⟨Z345,Z3810,Z7838,Z345⟩,⟨Z1392,Z4859,Z1392,Z1392⟩,⟨Z2077,(R Z5479 u126 126),Z2077,Z2077⟩,⟨Z2822,(R (R Z6806 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u109 Z659 109),Z4200,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1579,(R (R (R Z4982 u26 26) u76 76) u90 90),Z1579,Z1579⟩,⟨(R u107 Z2239 107),(R (R Z5604 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),(R Z7010 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z969,(R (R Z4468 u26 26) u90 90),Z969,Z969⟩,⟨Z1746,Z5223,Z1746,Z1746⟩,⟨Z2478,(R Z5730 u126 126),Z2478,Z2478⟩,⟨Z3272,Z7457,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z177,Z3617,(R (R Z7673 u24 24) u88 88),Z177⟩,⟨Z1161,Z4792,Z1161,Z1161⟩,⟨Z1990,Z5373,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3866,Z366,Z366⟩,⟨Z1430,(R Z4892 u126 126),Z1430,Z1430⟩,⟨Z2093,(R (R Z5512 u26 26) u90 90),Z2093,Z2093⟩,⟨Z2841,Z6844,Z2841,Z2841⟩⟩,⟨⟨Z764,Z4272,Z764,Z764⟩,⟨Z1600,(R Z5004 u76 76),Z1600,Z1600⟩,⟨(R u45 Z2299 45),(R (R Z5625 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3098 124),(R (R Z7110 u24 24) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z998,Z4552,Z998,Z998⟩,⟨Z1782,(R (R Z5246 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z5763,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3310,(R (R Z7511 u24 24) u88 88),Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7530,(R u1 Z18 1)⟩,⟨Z1009,Z4572,Z1009,Z1009⟩,⟨(R u107 Z1815 107),(R Z5256 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),Z5769,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3637,(R (R Z7679 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z1166,Z4799,Z1166,Z1166⟩,⟨(R Z1995 u70 70),Z5381,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2719 113),(R (R Z6457 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3876,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u124 Z1448 124),Z4900,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2098,(R (R (R Z5519 u26 26) u90 90) u126 126),Z2098,Z2098⟩,⟨Z2848,Z6855,Z2848,Z2848⟩⟩,⟨⟨(R Z775 u80 80),Z4316,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1605,(R Z5011 u76 76),Z1605,Z1605⟩,⟨(R u45 Z2309 45),(R (R Z5631 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3103 124),(R (R Z7117 u24 24) u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R (R Z7577 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),Z4648,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1864,Z5276,Z1864,Z1864⟩,⟨(R u113 Z2554 113),Z5792,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3686,Z7769,(R Z268 u14 14)⟩,⟨(R Z1195 u88 88),Z4821,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2043,(R (R Z5432 u26 26) u90 90),Z2043,Z2043⟩,⟨Z2772,Z6642,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z503 78),Z4004,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1503,(R (R (R Z4939 u26 26) u76 76) u90 90),Z1503,Z1503⟩,⟨Z2198,Z5566,Z2198,Z2198⟩,⟨Z2880,(R (R (R Z6934 u24 24) u70 70) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4364 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1622,(R (R Z5040 u76 76) u126 126),Z1622,Z1622⟩,⟨(R u109 Z2327 109),(R Z5661 u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3179,Z7253,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7631,Z88⟩,⟨Z1091,(R Z4737 u76 76),Z1091,Z1091⟩,⟨Z1887,(R (R Z5314 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z5834,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,Z3761,Z7811,Z331⟩,⟨Z1361,Z4839,Z1361,Z1361⟩,⟨Z2060,Z5455,Z2060,Z2060⟩,⟨Z2804,Z6784,Z2804,Z2804⟩⟩,⟨⟨(R u16 Z584 16),(R Z4080 u76 76),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u78 Z1548 78),(R Z4965 u76 76),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2226 107),(R (R Z5592 u26 26) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2975 124),(R (R (R Z6977 u24 24) u70 70) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4434 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5209 u26 26) u90 90),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5701,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3252,(R (R Z7427 u24 24) u88 88),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z158,Z3585,(R (R Z7658 u24 24) u88 88),Z158⟩,⟨Z1130,Z4774,Z1130,Z1130⟩,⟨Z1959,Z5353,Z1959,Z1959⟩,⟨Z2667,(R Z5864 u126 126),Z2667,Z2667⟩⟩,⟨⟨Z350,Z3822,Z350,Z350⟩,⟨Z1403,(R Z4866 u126 126),Z1403,Z1403⟩,⟨Z2082,Z5489,Z2082,Z2082⟩,⟨Z2830,(R (R Z6820 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z716 78),Z4214,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1584,(R (R (R Z4987 u26 26) u76 76) u90 90),Z1584,Z1584⟩,⟨(R u43 Z2244 43),(R (R Z5610 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3085 124),(R Z7024 u70 70),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z981,Z4496,Z981,Z981⟩,⟨Z1769,Z5234,Z1769,Z1769⟩,⟨(R Z2486 u80 80),Z5743,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3280,(R (R Z7489 u24 24) u88 88),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7542,(R u65 Z22 65)⟩,⟨Z1019,(R Z4584 u126 126),Z1019,Z1019⟩,⟨(R u107 Z1828 107),Z5260,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),Z5774,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3653,(R (R Z7686 u24 24) u88 88),(R Z192 u76 76)⟩,⟨(R Z1172 u24 24),Z4804,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2009,(R Z5410 u126 126),Z2009,Z2009⟩,⟨Z2731,(R (R Z6462 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨Z1467,(R Z4923 u76 76),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5527,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2857,Z6860,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z784 16),Z4324,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1610,(R Z5015 u76 76),Z1610,Z1610⟩,⟨(R u109 Z2314 109),(R (R Z5637 u26 26) u90 90),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3115 45),Z7158,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z7601,(R u1 Z41 1)⟩,⟨Z1057,Z4692,Z1057,Z1057⟩,⟨Z1873,Z5284,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z5807,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3712,Z7775,(R Z272 u14 14)⟩,⟨(R Z1199 u88 88),(R (R Z4826 u26 26) u90 90),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,(R (R Z5436 u26 26) u90 90),Z2048,Z2048⟩,⟨(R Z2781 u126 126),(R Z6723 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4032,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1513,(R Z4947 u76 76),Z1513,Z1513⟩,⟨Z2204,Z5573,Z2204,Z2204⟩,⟨(R Z2890 u88 88),(R (R (R Z6947 u24 24) u70 70) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4380,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1628 16),(R (R Z5049 u76 76) u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 Z2331 45),Z5665,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z7402,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z113,Z3519,(R (R Z7644 u24 24) u88 88),Z113⟩,⟨Z1100,(R Z4742 u76 76),Z1100,Z1100⟩,⟨(R u45 Z1892 45),Z5335,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,Z5842,Z2647,Z2647⟩⟩,⟨⟨Z335,Z3765,Z7819,Z335⟩,⟨Z1381,(R Z4847 u126 126),Z1381,Z1381⟩,⟨Z2064,Z5460,Z2064,Z2064⟩,⟨Z2815,Z6792,Z2815,Z2815⟩⟩,⟨⟨(R u45 Z637 45),(R Z4096 u76 76),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1572,(R Z4969 u76 76),Z1572,Z1572⟩,⟨(R u107 Z2230 107),(R (R Z5597 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z6981 u24 24) u70 70) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z954,(R (R Z4450 u26 26) u90 90),Z954,Z954⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5214,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5712,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3261,(R (R Z7431 u24 24) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z162,Z3595,(R (R Z7663 u24 24) u88 88),Z162⟩,⟨(R (R Z1144 u70 70) u88 88),Z4783,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1970,Z5357,Z1970,Z1970⟩,⟨(R u124 Z2672 124),(R (R Z5984 u24 24) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z354,Z3827,Z354,Z354⟩,⟨Z1410,Z4871,Z1410,Z1410⟩,⟨Z2086,Z5499,Z2086,Z2086⟩,⟨Z2834,(R (R Z6824 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4236,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1588,(R Z4992 u76 76),Z1588,Z1588⟩,⟨(R u43 Z2251 43),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3091 124),Z7076,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z986,Z4512,Z986,Z986⟩,⟨Z1773,(R (R Z5238 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u113 Z2507 113),(R Z5752 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3297 124),(R (R Z7503 u24 24) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z7563,(R u65 Z26 65)⟩,⟨Z1029,Z4604,Z1029,Z1029⟩,⟨Z1850,Z5267,Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z5779,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3671,Z7706,(R u65 Z231 65)⟩,⟨Z1187,Z4809,Z1187,Z1187⟩,⟨Z2021,(R Z5417 u126 126),Z2021,Z2021⟩,⟨Z2749,(R (R Z6476 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1489,(R Z4928 u76 76),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5540 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2866 u24 24),(R Z6888 u70 70),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u16 Z794 16),Z4340,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1614,(R Z5022 u76 76),Z1614,Z1614⟩,⟨(R u109 Z2319 109),(R (R Z5643 u26 26) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3147 109),(R (R Z7203 u24 24) u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,Z7606,(R u1 Z45 1)⟩,⟨Z1072,(R Z4704 u126 126),Z1072,Z1072⟩,⟨Z1877,Z5298,Z1877,Z1877⟩,⟨(R u49 Z2588 49),(R Z5816 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z309,Z3733,Z7781,Z309⟩,⟨Z1293,(R (R Z4830 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2052,(R (R (R Z5441 u26 26) u90 90) u126 126),Z2052,Z2052⟩,⟨(R Z2785 u126 126),Z6739,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4056 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1517,(R Z4954 u76 76),Z1517,Z1517⟩,⟨(R u43 Z2212 43),Z5580,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),(R Z6963 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z907 u26 26),Z4404,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u16 Z1644 16),(R (R Z5056 u76 76) u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u45 Z2337 45),(R Z5670 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3232,(R (R Z7411 u24 24) u88 88),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R (R Z7648 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1104,(R Z4747 u76 76),Z1104,Z1104⟩,⟨(R u109 Z1930 109),(R (R Z5341 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2653 u60 60),(R Z5848 u126 126),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z342,Z3795,Z7829,Z342⟩,⟨Z1388,Z4852,Z1388,Z1388⟩,⟨Z2068,Z5474,Z2068,Z2068⟩,⟨Z2819,Z6801,Z2819,Z2819⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4120 u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1576,(R (R (R Z4979 u26 26) u76 76) u90 90),Z1576,Z1576⟩,⟨(R u107 Z2236 107),(R (R Z5601 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7002 u70 70),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z960,(R (R (R Z4462 u26 26) u90 90) u126 126),Z960,Z960⟩,⟨Z1742,(R Z5220 u126 126),Z1742,Z1742⟩,⟨(R u16 Z2455 16),Z5720,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3266,Z7448,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z167,Z3614,(R (R Z7668 u24 24) u88 88),Z167⟩,⟨Z1148,Z4788,Z1148,Z1148⟩,⟨Z1981,Z5363,Z1981,Z1981⟩,⟨Z2681,(R (R Z6302 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z360,Z3831,Z360,Z360⟩,⟨Z1418,Z4879,Z1418,Z1418⟩,⟨Z2090,(R (R Z5509 u26 26) u90 90),Z2090,Z2090⟩,⟨Z2838,(R (R Z6828 u24 24) u88 88),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z729 16),Z4252,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1592,(R Z5001 u76 76),Z1592,Z1592⟩,⟨(R u107 Z2273 107),(R (R Z5621 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3095 124),Z7099,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z992,Z4536,Z992,Z992⟩,⟨Z1779,(R (R Z5242 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R Z5759 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3307 124),(R (R Z7508 u24 24) u88 88),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3405,(R (R Z7570 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),Z4624,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1859,Z5271,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z5785,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,Z7745,(R u65 Z239 65)⟩,⟨Z1191,Z4814,Z1191,Z1191⟩,⟨Z2032,Z5422,Z2032,Z2032⟩,⟨Z2756,(R (R Z6492 u24 24) u88 88),Z2756,Z2756⟩⟩,⟨⟨Z474,Z3984,Z474,Z474⟩,⟨Z1497,(R Z4932 u76 76),Z1497,Z1497⟩,⟨Z2176,Z5547,Z2176,Z2176⟩,⟨Z2872,(R Z6895 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),Z4351,(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1618,(R Z5028 u76 76),Z1618,Z1618⟩,⟨(R u109 Z2323 109),(R (R Z5649 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3169,Z7219,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,Z7611,(R u65 Z69 65)⟩,⟨Z1082,Z4720,Z1082,Z1082⟩,⟨Z1883,Z5306,Z1883,Z1883⟩,⟨(R u113 Z2605 113),Z5828,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3756,Z7797,Z320⟩,⟨(R Z1304 u90 90),(R (R Z4834 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2056,Z5446,Z2056,Z2056⟩,⟨Z2796,Z6760,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4070 u26 26) u76 76) u90 90),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1523,(R Z4959 u76 76),Z1523,Z1523⟩,⟨(R u43 Z2222 43),(R (R Z5588 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R (R (R Z6972 u24 24) u70 70) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4422 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1658,Z5203,Z1658,Z1658⟩,⟨(R u109 Z2360 109),(R Z5691 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,(R (R Z7423 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3577,(R (R Z7654 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1114,Z4769,Z1114,Z1114⟩,⟨Z1943,(R (R Z5347 u26 26) u90 90),Z1943,Z1943⟩,⟨(R u124 Z2662 124),Z5856,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z346,Z3811,Z7839,Z346⟩,⟨Z1393,Z4860,Z1393,Z1393⟩,⟨Z2078,Z5480,Z2078,Z2078⟩,⟨Z2823,Z6808,Z2823,Z2823⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4204 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1580,(R (R (R Z4983 u26 26) u76 76) u90 90),Z1580,Z1580⟩,⟨(R u107 Z2240 107),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3044 107),(R Z7012 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z970,Z4472,Z970,Z970⟩,⟨Z1749,Z5224,Z1749,Z1749⟩,⟨Z2482,Z5731,Z2482,Z2482⟩,⟨Z3273,Z7464,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z179,Z3619,(R (R Z7674 u24 24) u88 88),Z179⟩,⟨Z1162,Z4794,Z1162,Z1162⟩,⟨(R Z1991 u70 70),Z5375,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2712 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3868,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1434 u26 26),Z4894,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2094,(R (R Z5513 u26 26) u90 90),Z2094,Z2094⟩,⟨Z2842,Z6847,Z2842,Z2842⟩⟩,⟨⟨Z767,Z4284,Z767,Z767⟩,⟨Z1601,(R Z5005 u76 76),Z1601,Z1601⟩,⟨(R u45 Z2300 45),(R (R Z5626 u26 26) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3099 124),(R (R Z7112 u24 24) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z999,Z4556,Z999,Z999⟩,⟨Z1784,Z5247,Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z5764,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3314 u126 126),Z7522,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7531,(R u65 Z19 65)⟩,⟨(R Z1010 u24 24),Z4574,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u107 Z1818 107),Z5257,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z5770,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3639,(R (R Z7681 u24 24) u88 88),(R Z189 u76 76)⟩,⟨Z1167,(R (R Z4800 u26 26) u90 90),Z1167,Z1167⟩,⟨Z1996,Z5393,Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3877,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u124 Z1457 124),(R Z4903 u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2099,(R (R Z5520 u26 26) u90 90),Z2099,Z2099⟩,⟨Z2851,Z6856,Z2851,Z2851⟩⟩,⟨⟨Z776,(R (R Z4318 u26 26) u90 90),Z776,Z776⟩,⟨Z1606,(R Z5012 u76 76),Z1606,Z1606⟩,⟨(R u45 Z2310 45),(R (R Z5633 u26 26) u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3104 124),Z7139,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3436,Z7584,(R u1 Z37 1)⟩,⟨Z1042,Z4656,Z1042,Z1042⟩,⟨Z1866,Z5278,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z5794 u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3707,Z7770,(R Z269 u14 14)⟩,⟨(R Z1196 u88 88),Z4822,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,(R (R Z5433 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2773,(R Z6718 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4008,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1506,(R Z4940 u76 76),Z1506,Z1506⟩,⟨Z2201,Z5567,Z2201,Z2201⟩,⟨Z2883,(R Z6937 u70 70),Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4370 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1623,(R Z5042 u76 76),Z1623,Z1623⟩,⟨(R u109 Z2328 109),Z5662,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3180,Z7279,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,(R (R Z7634 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1093,(R (R (R Z4738 u26 26) u76 76) u90 90),Z1093,Z1093⟩,⟨Z1888,(R (R Z5327 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z5837 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,Z3762,Z7812,Z332⟩,⟨Z1362,Z4841,Z1362,Z1362⟩,⟨Z2061,Z5456,Z2061,Z2061⟩,⟨Z2806,Z6788,Z2806,Z2806⟩⟩,⟨⟨Z589,(R Z4084 u76 76),Z589,Z589⟩,⟨(R u78 Z1553 78),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2227 107),(R (R Z5593 u26 26) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2986 124),(R (R (R Z6978 u24 24) u70 70) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z936,(R (R Z4436 u26 26) u90 90),Z936,Z936⟩,⟨(R (R Z1676 u80 80) u88 88),Z5210,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5707 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3255,(R (R Z7428 u24 24) u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z159,Z3589,(R (R Z7659 u24 24) u88 88),Z159⟩,⟨Z1139,Z4776,Z1139,Z1139⟩,⟨Z1962,Z5354,Z1962,Z1962⟩,⟨(R u124 Z2668 124),Z5865,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z351,Z3823,Z351,Z351⟩,⟨Z1407,Z4867,Z1407,Z1407⟩,⟨Z2083,Z5490,Z2083,Z2083⟩,⟨Z2831,(R (R Z6821 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4216,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1585,(R (R (R (R Z4989 u26 26) u76 76) u90 90) u126 126),Z1585,Z1585⟩,⟨(R u43 Z2246 43),(R (R Z5611 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3087 124),(R Z7026 u70 70),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z983,Z4498,Z983,Z983⟩,⟨Z1770,(R (R Z5235 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R Z5745 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3284,Z7492,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,Z7543,(R u65 Z23 65)⟩,⟨Z1023,Z4588,Z1023,Z1023⟩,⟨Z1833,Z5261,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z5775,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3654,(R (R Z7687 u24 24) u88 88),(R Z193 u76 76)⟩,⟨(R Z1173 u24 24),Z4805,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2017,Z5411,Z2017,Z2017⟩,⟨Z2734,(R (R Z6464 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z429,Z3881,Z429,Z429⟩,⟨Z1468,(R (R (R Z4924 u26 26) u76 76) u90 90),Z1468,Z1468⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5530 u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2861,Z6873,Z2861,Z2861⟩⟩,⟨⟨(R u16 Z785 16),Z4334,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1611,(R (R Z5019 u76 76) u126 126),Z1611,Z1611⟩,⟨(R u109 Z2315 109),(R (R Z5638 u26 26) u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3121 45),Z7159,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z7602,(R u1 Z42 1)⟩,⟨Z1065,Z4694,Z1065,Z1065⟩,⟨Z1874,Z5288,Z1874,Z1874⟩,⟨Z2575,(R Z5809 u126 126),Z2575,Z2575⟩⟩,⟨⟨(R Z273 u14 14),Z3716,Z7776,(R Z273 u14 14)⟩,⟨Z1200,(R (R Z4827 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2049,(R (R Z5437 u26 26) u90 90),Z2049,Z2049⟩,⟨(R Z2782 u126 126),(R Z6727 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4036,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1514,(R (R Z4950 u76 76) u126 126),Z1514,Z1514⟩,⟨Z2205,Z5576,Z2205,Z2205⟩,⟨(R Z2891 u88 88),(R Z6958 u70 70),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z883,Z4384,Z883,Z883⟩,⟨(R u16 Z1631 16),(R Z5050 u76 76),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 Z2332 45),Z5666,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3184,Z7406,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R (R Z7645 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1101,(R Z4743 u76 76),Z1101,Z1101⟩,⟨(R u109 Z1918 109),(R Z5338 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2649 u60 60),Z5843,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z336,Z3773,Z7820,Z336⟩,⟨Z1382,Z4848,Z1382,Z1382⟩,⟨Z2065,(R Z5462 u126 126),Z2065,Z2065⟩,⟨Z2816,(R (R Z6794 u24 24) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u45 Z638 45),(R Z4104 u76 76),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1573,(R Z4972 u76 76),Z1573,Z1573⟩,⟨(R u107 Z2232 107),(R (R Z5598 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6997 u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z957,(R (R Z4451 u26 26) u90 90),Z957,Z957⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5215,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5713,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3262,(R (R Z7432 u24 24) u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z164,Z3596,(R (R Z7664 u24 24) u88 88),Z164⟩,⟨(R (R Z1145 u70 70) u88 88),Z4785,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1972,Z5358,Z1972,Z1972⟩,⟨Z2673,(R (R (R Z6054 u24 24) u70 70) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u16 Z355 16),Z3828,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1411,Z4872,Z1411,Z1411⟩,⟨Z2087,(R Z5501 u126 126),Z2087,Z2087⟩,⟨Z2835,(R (R Z6825 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4240,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1589,(R Z4994 u76 76),Z1589,Z1589⟩,⟨(R u107 Z2269 107),(R (R Z5616 u26 26) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3092 124),Z7087,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z988,Z4516,Z988,Z988⟩,⟨Z1774,(R (R Z5239 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z5754,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3298,(R (R Z7504 u24 24) u88 88),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R (R Z7567 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1030,Z4608,Z1030,Z1030⟩,⟨Z1853,Z5268,Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z5781 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,Z7708,(R u65 Z232 65)⟩,⟨Z1188,(R Z4811 u126 126),Z1188,Z1188⟩,⟨Z2022,(R (R Z5418 u26 26) u90 90),Z2022,Z2022⟩,⟨Z2750,(R (R Z6477 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,(R Z4929 u76 76),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5541,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,(R (R (R Z6889 u24 24) u70 70) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z795 16),Z4342,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1615,(R Z5023 u76 76),Z1615,Z1615⟩,⟨(R u109 Z2320 109),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3150 109),Z7214,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,Z7608,(R u65 Z63 65)⟩,⟨Z1076,Z4708,Z1076,Z1076⟩,⟨Z1878,Z5299,Z1878,Z1878⟩,⟨(R u113 Z2602 113),Z5818,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,Z3735,Z7782,Z310⟩,⟨Z1296,(R (R Z4831 u26 26) u90 90),Z1296,Z1296⟩,⟨Z2053,(R (R Z5442 u26 26) u90 90),Z2053,Z2053⟩,⟨(R Z2786 u126 126),Z6740,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4062 u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,(R Z4955 u76 76),Z1518,Z1518⟩,⟨(R u43 Z2213 43),(R Z5582 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R Z6965 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z908 u26 26),Z4408,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1647 u24 24),(R (R Z5195 u26 26) u90 90),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u109 Z2356 109),Z5671,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3234,Z7414,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R (R Z7651 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1105,(R (R Z4749 u76 76) u126 126),Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R (R Z5342 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2654 u60 60),(R Z5852 u126 126),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z343,Z3799,Z7836,Z343⟩,⟨Z1389,Z4854,Z1389,Z1389⟩,⟨Z2069,Z5476,Z2069,Z2069⟩,⟨Z2820,Z6803,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4194,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1577,(R (R (R Z4980 u26 26) u76 76) u90 90),Z1577,Z1577⟩,⟨(R u107 Z2237 107),(R (R Z5602 u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3037 107),(R Z7003 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z967,(R (R (R Z4464 u26 26) u90 90) u126 126),Z967,Z967⟩,⟨Z1743,Z5221,Z1743,Z1743⟩,⟨Z2456,(R Z5723 u126 126),Z2456,Z2456⟩,⟨Z3267,Z7452,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z173,Z3615,(R (R Z7669 u24 24) u88 88),Z173⟩,⟨Z1159,Z4789,Z1159,Z1159⟩,⟨Z1983,Z5368,Z1983,Z1983⟩,⟨(R u49 Z2682 49),(R (R Z6304 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3854,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1419,(R Z4881 u126 126),Z1419,Z1419⟩,⟨Z2091,(R (R Z5510 u26 26) u90 90),Z2091,Z2091⟩,⟨Z2839,Z6839,Z2839,Z2839⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4262 u26 26) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1597,(R Z5002 u76 76),Z1597,Z1597⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3096 124),Z7101,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z993,Z4540,Z993,Z993⟩,⟨Z1780,(R (R Z5243 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2512 113),Z5760,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3308 124),(R (R Z7509 u24 24) u88 88),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R (R Z7571 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),Z4632,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1860,Z5272,Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z5788 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3682,Z7751,(R Z244 u70 70)⟩,⟨Z1192,Z4815,Z1192,Z1192⟩,⟨Z2035,Z5424,Z2035,Z2035⟩,⟨Z2757,Z6553,Z2757,Z2757⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3986,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1498,(R Z4933 u76 76),Z1498,Z1498⟩,⟨Z2177,(R Z5549 u126 126),Z2177,Z2177⟩,⟨Z2874,(R Z6897 u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4352,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1619,(R Z5031 u76 76),Z1619,Z1619⟩,⟨(R u109 Z2324 109),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3171,(R (R Z7229 u24 24) u88 88),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z7612,(R u65 Z70 65)⟩,⟨Z1083,(R Z4732 u126 126),Z1083,Z1083⟩,⟨Z1884,(R Z5308 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2612 113),(R Z5830 u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z323,Z3758,Z7798,Z323⟩,⟨(R Z1305 u90 90),(R (R (R Z4836 u26 26) u90 90) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2057,Z5447,Z2057,Z2057⟩,⟨Z2797,Z6779,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4072 u26 26) u76 76) u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1528,(R Z4961 u76 76),Z1528,Z1528⟩,⟨(R u43 Z2223 43),(R (R Z5589 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R (R (R Z6973 u24 24) u70 70) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4426 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1664,(R Z5206 u126 126),Z1664,Z1664⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5693,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3239,(R (R Z7424 u24 24) u88 88),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R (R Z7655 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1115,Z4770,Z1115,Z1115⟩,⟨Z1950,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1950,Z1950⟩,⟨(R u124 Z2663 124),(R Z5858 u126 126),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z347,Z3813,Z7841,Z347⟩,⟨Z1394,Z4861,Z1394,Z1394⟩,⟨Z2079,Z5481,Z2079,Z2079⟩,⟨Z2827,Z6812,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z663 109),Z4206,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1581,(R (R (R Z4984 u26 26) u76 76) u90 90),Z1581,Z1581⟩,⟨(R u107 Z2241 107),(R (R Z5607 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3079 124),(R Z7013 u70 70),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z971,Z4474,Z971,Z971⟩,⟨Z1754,Z5225,Z1754,Z1754⟩,⟨(R Z2483 u80 80),Z5733,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3274,Z7465,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z180,Z3620,(R (R Z7675 u24 24) u88 88),Z180⟩,⟨Z1163,Z4795,Z1163,Z1163⟩,⟨(R Z1992 u70 70),Z5377,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2713 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3873,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z4896 u126 126),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2095,(R (R Z5514 u26 26) u90 90),Z2095,Z2095⟩,⟨Z2843,Z6849,Z2843,Z2843⟩⟩,⟨⟨(R Z772 u80 80),Z4292,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1602,(R Z5007 u76 76),Z1602,Z1602⟩,⟨(R u45 Z2301 45),(R (R Z5627 u26 26) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3100 124),(R (R Z7114 u24 24) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z1003,Z4560,Z1003,Z1003⟩,⟨(R u43 Z1789 43),Z5248,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z5766 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7525,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36083 ok36083)
