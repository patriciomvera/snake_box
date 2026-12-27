import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 7674638258362913259556) (lf 57349)) (node (lf 8412526040113556504708) (lf 7526956208386795044880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 8855337962174994251806) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 950363987596787772) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869319544422404) (lf 3375425) (lf 8707718980185845383210) (lf 79791760605869319544422404)) (node (lf 130304812884133) (lf 9371783738148436525072) (lf 130304812884133) (lf 130304812884133)) (node (lf 936859236700815496) (lf 9298059827641410191404) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590573) (lf 8707601867903835865096) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175837705) (lf 3506545) (lf 9003074060844199149628) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 7600959361861928157208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432137) (lf 9298239979323086733370) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107210014928) (lf 1044916484389896204) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1253401) (lf 113260637044764) (lf 1253401) (lf 1253401)) (node (lf 67623924949035) (lf 954863182198259740) (lf 67623924949035) (lf 67623924949035)) (node (lf 1663131) (lf 950357387842568212) (lf 1663131) (lf 1663131)) (node (lf 16846250171) (lf 6936723447322287325198) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597575) (lf 3277077) (lf 8560145024297365651492) (lf 1597575)) (node (lf 57727112241161) (lf 1080943082922541072) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 9372080983420424912926) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1044951125180874820) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 3375437) (lf 9002857881465015205936) (lf 2885804043)) (node (lf 16040468623) (lf 9372026932528314974224) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162573) (lf 7527109350565335220276) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194319) (lf 8560054936911655288840) (lf 16175194319) (lf 16175194319))) (node (node (lf 936845489248256136) (lf 3359103) (lf 9445804936808404729936) (lf 936845489248256136)) (node (lf 12148170917) (lf 9372026936926361485336) (lf 12148170917) (lf 12148170917)) (node (lf 1728659) (lf 9372026969911710318676) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 792726996127137804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550627475) (lf 878304192522305566) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1144024264971190300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 950367284521107492) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 7674701296663068655630) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 6936768496512700645414) (lf 4630683653)) (node (lf 15772115115) (lf 837748699420753936) (lf 15772115115) (lf 15772115115)) (node (lf 8412670170696942895236) (lf 918836583665713192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 1153051261139943532) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 9003056039848619868208) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 6641539518842936737816) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 9372080995515052818484) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722695761) (lf 8560136001704948105224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801155093) (lf 878301992559493136) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 100059182333980) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 1044951121154342920) (lf 729159) (lf 729159)) (node (lf 8523800631) (lf 846774590507466764) (lf 8523800631) (lf 8523800631))) (node (node (lf 104464276177038) (lf 1080971125167358006) (lf 104464276177038) (lf 104464276177038)) (node (lf 8389107757) (lf 774706000279437342) (lf 8389107757) (lf 8389107757)) (node (lf 876611) (lf 1098994318696153126) (lf 876611) (lf 876611)) (node (lf 9445881521099734106302) (lf 8560081965106489327636) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 8781695105466144456742) (lf 13355786375)) (node (lf 33538393350157) (lf 7600869285471334072336) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485877828) (lf 7527082324569524437036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792429645) (lf 7010402333927667777544) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671480971) (lf 3342697) (lf 9445588753031174275132) (lf 10671480971)) (node (lf 1466419) (lf 7600833261072361553944) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 8855364996966898057270) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419363561) (lf 9445777875628221857800) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954862087049461892) (lf 1080971123154092056) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841255) (lf 1080958476085461020) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 134154579509260) (lf 5973385241) (lf 5973385241)) (node (lf 2105589) (lf 1062963868517138444) (lf 2105589) (lf 2105589))) (node (node (lf 1351717) (lf 1144027568137027662) (lf 1351717) (lf 1351717)) (node (lf 4228341815) (lf 9371720695450234617886) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 950373882396278832) (lf 1876069) (lf 1876069)) (node (lf 2105597) (lf 6936723459416915230756) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 9445525689442251440164) (lf 90119)) (node (lf 10847144904496058220550) (lf 9297843639466133225488) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1144019321196298398) (lf 8855355976573503766558) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15369543845) (lf 1044951124644003900) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 3522881) (lf 9445795908718429044778) (lf 110510650499207)) (node (lf 1062952877965025450) (lf 7600977371862391160848) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1663051) (lf 9298077842039919706156) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 6494001586253917896712) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44533509398541) (lf 3342709) (lf 9445831947411052724284) (lf 44533509398541)) (node (lf 33538661834789) (lf 7822338305145354944536) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 9372081006510169096264) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 792723697592205324) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268893333) (lf 131948911812636) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 900822184887795740) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241820749) (lf 950373880517230612) (lf 6241820749) (lf 6241820749)) (node (lf 70926889558077) (lf 6567833601843698991118) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1335443) (lf 3375389) (lf 8560226089090658467876) (lf 1335443)) (node (lf 57727649128457) (lf 6346391609265000529936) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412161093) (lf 918828887084204072) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807456308923179341512744) (lf 1153037516237963332) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 3490125) (lf 8560172052492199690288) (lf 11476885643)) (node (lf 12819193999) (lf 774702701744455704) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947084) (lf 7600977391653600460852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372026984762366017742) (lf 7674638242969750470664) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 3473791) (lf 9445804950002544263272) (lf 10134659219)) (node (lf 134702322573477) (lf 810734797835190300) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 116007603634184) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 1044928579017981964) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946329101) (lf 1080971123556745246) (lf 1946329101) (lf 1946329101)) (node (lf 4094124085) (lf 1135019264605519900) (lf 4094124085) (lf 4094124085)) (node (lf 17181671632) (lf 1071972720797663268) (lf 17181671632) (lf 17181671632)) (node (lf 9445872513900345000124) (lf 8781587005880947834894) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221568645) (lf 3260715) (lf 8560090982201348735014) (lf 13221568645)) (node (lf 33538393350187) (lf 6641602564839673528336) (lf 33538393350187) (lf 33538393350187)) (node (lf 6912860231) (lf 954873077803057192) (lf 6912860231) (lf 6912860231)) (node (lf 16846266603) (lf 639585914816921608) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017453136398098436) (lf 3440987) (lf 9445795912016963928112) (lf 81000834017453136398098436)) (node (lf 3288702993) (lf 7526983234382605828120) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 9297996782744185028662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 70926084153425) (lf 9445579717244617195528) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 83418980840614172431630340) (lf 1135014318145765392) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544503578662) (lf 113254932480028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 974931) (lf 1153037512211431432) (lf 974931) (lf 974931)) (node (lf 2023607) (lf 936852081955274764) (lf 2023607) (lf 2023607))) (node (node (lf 253969) (lf 918841538850160698) (lf 253969) (lf 253969)) (node (lf 95509714816837451367415836) (lf 927828389891735582) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990885) (lf 950362886877184042) (lf 1990885) (lf 1990885)) (node (lf 1148555360443678910) (lf 9002812830075578630164) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 8560081977201117233194) (lf 11208417415)) (node (lf 59927477723173) (lf 9371756716550672252944) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485861384) (lf 6863008545114027376684) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 110016824868412175078228012) (lf 6936642379230459625480) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7600770206283894702214) (lf 3309933) (lf 8781532987974186729532) (lf 7600770206283894702214)) (node (lf 63225878470707) (lf 8855247886883911794712) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843418185) (lf 9298113876334496874550) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363505) (lf 9445831918823750402056) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3691241495) (lf 94568939094044) (lf 3691241495) (lf 3691241495)) (node (lf 1499317) (lf 837768490630152220) (lf 1499317) (lf 1499317)) (node (lf 761883) (lf 950352989393338382) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 1071984262045827084) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044227608610) (lf 1144046257687216240) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341879) (lf 6863008537417445982238) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 1098994319367241776) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 8707610890496253411364) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 7010609514903689986084) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 774698303697944592) (lf 15503646887) (lf 15503646887)) (node (lf 516145) (lf 8855364983772758523934) (lf 516145) (lf 516145)) (node (lf 7047274535) (lf 1071972722408276028) (lf 7047274535) (lf 7047274535))) (node (node (lf 684626317392527492) (lf 3227973) (lf 8707664940288851722288) (lf 684626317392527492)) (node (lf 12819243179) (lf 7822347307946563190800) (lf 12819243179) (lf 12819243179)) (node (lf 13758980235) (lf 8855392013067104190508) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 3219847) (lf 9445795923012080205892) (lf 97316511015049)) (node (lf 64324987412517) (lf 7822347312344609701912) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178546321) (lf 9298239989218691383372) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577896691) (lf 936838887815544844) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 138549404860444) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 1080966172666970140) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241755165) (lf 1098994317488193556) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419772) (lf 7674638246268285353998) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 872488965) (lf 3260709) (lf 8707908128071660404772) (lf 872488965)) (node (lf 10994736873683535806474) (lf 7379409277394614468624) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 97926681115943859833552900) (lf 918833285130780712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404873) (lf 1153037517043269712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957888523) (lf 3490127) (lf 9445615768031868780592) (lf 24740957888523)) (node (lf 16040583335) (lf 900803493189877784) (lf 16040583335) (lf 16040583335)) (node (lf 130306155323589) (lf 9371864822732938641460) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946257) (lf 9445525674049088651272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013756563) (lf 878285499884830736) (lf 12013756563) (lf 12013756563)) (node (lf 16443220149) (lf 918821190502694940) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726246480931749908) (lf 950350789967396872) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549845) (lf 846773490995822604) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237020685) (lf 107213926793256) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 1135020364117164060) (lf 33539064504349) (lf 33539064504349)) (node (lf 2097360) (lf 950357389050527782) (lf 2097360) (lf 2097360)) (node (lf 2089087) (lf 6567779561946705330196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3211569) (lf 8560136018197622521894) (lf 1105927)) (node (lf 24741897609229) (lf 7527046280379342618640) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512007) (lf 954876376337989672) (lf 13490512007) (lf 13490512007)) (node (lf 16846250155) (lf 855758700151930888) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593089371192508422) (lf 3162467) (lf 8707709977384637136946) (lf 9961593089371192508422)) (node (lf 7583703081) (lf 9297870665461944008728) (lf 7583703081) (lf 7583703081)) (node (lf 1071971074416656582) (lf 9298059833138968330294) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 111225344864161882050265136) (lf 9445615746041636225032) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117110136283283) (lf 83567380234264) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388647) (lf 139646432772124) (lf 12282388647) (lf 12282388647)) (node (lf 1728711) (lf 116009885581324) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 1098981670956531724) (lf 17114783927) (lf 17114783927))) (node (node (lf 303139) (lf 1135014320964337722) (lf 303139) (lf 303139)) (node (lf 139100905971885) (lf 1144001175226744862) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990887) (lf 1044951123436044330) (lf 1990887) (lf 1990887)) (node (lf 8658083953) (lf 8707709960891962720276) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 22541129293829) (lf 3391803) (lf 7010609518202224869418) (lf 22541129293829)) (node (lf 103915728511147) (lf 7600878292670588829712) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107132035271) (lf 9297978762848117375020) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854093) (lf 3244399) (lf 8707800054874742849596) (lf 26939175854093)) (node (lf 92487031319405306755432466) (lf 9297978751853001097240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 101553901283135817486237712) (lf 9372080996614564446262) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856689) (lf 846754799297871884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893319) (lf 100066497314844) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 954862082686615580) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 950367283044712462) (lf 1810643) (lf 1810643)) (node (lf 17114833147) (lf 1153055653616320524) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413499013) (lf 684626310076760080) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823216705567) (lf 7822239229252087496734) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564549) (lf 950367285460631602) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 6936741473815424745508) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 8707709969688055742500) (lf 1335429)) (node (lf 22542605918217) (lf 900799095143366672) (lf 22542605918217) (lf 22542605918217)) (node (lf 1056829) (lf 9298113863140357341214) (lf 1056829) (lf 1056829)) (node (lf 15638257831) (lf 950367286265937982) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803498022609028) (lf 3375433) (lf 7674692308155511570480) (lf 900803498022609028)) (node (lf 11879637135) (lf 8855391997673941401616) (lf 11879637135) (lf 11879637135)) (node (lf 1679437) (lf 9372080991117006307372) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573222) (lf 9002758780282980319240) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 96766755192968) (lf 3441021) (lf 9445777915210640457808) (lf 96766755192968)) (node (lf 64325524299797) (lf 8855392002071987912728) (lf 64325524299797) (lf 64325524299797)) (node (lf 696403) (lf 9298239990318203011150) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 1098968476816801804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959644171) (lf 139651063988252) (lf 3959644171) (lf 3959644171)) (node (lf 138001260109995) (lf 927851479636181020) (lf 138001260109995) (lf 138001260109995)) (node (lf 2072797) (lf 950356289404665892) (lf 2072797) (lf 2072797)) (node (lf 141304224719085) (lf 7674692289463813898254) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 9445795905419894161444) (lf 1409392645)) (node (lf 11611234443) (lf 9297870661063897497616) (lf 11611234443) (lf 11611234443)) (node (lf 117111747289221) (lf 918834384642424872) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241481) (lf 1153049062116687976) (lf 15638241481) (lf 15638241481))) (node (node (lf 42333143965709) (lf 3391829) (lf 9002947953457562779696) (lf 42333143965709)) (node (lf 1071953479747289230) (lf 1080947480969052184) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1062963875027697860) (lf 9298113875234985246772) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856913457) (lf 9445534681248343408648) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801122323) (lf 878288798419763216) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859460757) (lf 1134993975837704220) (lf 134702859460757) (lf 134702859460757)) (node (lf 990909030104334484) (lf 950362884595482632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461525) (lf 1062946276330831884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014031999119) (lf 1135014320561684532) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860061) (lf 1144030862041055260) (lf 68723570860061) (lf 68723570860061)) (node (lf 827459) (lf 950373881725190182) (lf 827459) (lf 827459)) (node (lf 115457138711704186097745982) (lf 9445471637450629873684) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 9445579733737291612198) (lf 2617368583)) (node (lf 59926403964941) (lf 9371720687753653223440) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 1135039055815114792) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478797) (lf 1062924286097981448) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956871) (lf 3342691) (lf 7231979464182001549372) (lf 9731956871)) (node (lf 11879686289) (lf 1143997876691861528) (lf 11879686289) (lf 11879686289)) (node (lf 1071970524325265550) (lf 8855355989767643299894) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192107241) (lf 9002947931467330224136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 810731505810817156) (lf 878304192119652376) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819292311) (lf 900814488306286620) (lf 12819292311) (lf 12819292311)) (node (lf 1630359) (lf 116011227922444) (lf 1630359) (lf 1630359)) (node (lf 17249001705) (lf 1062953972912341004) (lf 17249001705) (lf 17249001705))) (node (node (lf 1351843) (lf 1144026466477916236) (lf 1351843) (lf 1351843)) (node (lf 138551150198956) (lf 7527046288075924013086) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925283) (lf 1153037514493132842) (lf 1925283) (lf 1925283)) (node (lf 17249067249) (lf 8781713109969049321492) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 8707709972986590625834) (lf 40134926082057)) (node (lf 130304812884139) (lf 9371765723749927010320) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455598217) (lf 9371783753541599313964) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823917) (lf 7010501413119470108680) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898505) (lf 3408241) (lf 8781695117560772362300) (lf 44531361898505)) (node (lf 133602945163411) (lf 7822257240352062128152) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027448521) (lf 9298086856935755857978) (lf 14027448521) (lf 14027448521)) (node (lf 141303419314385) (lf 1071934784021839884) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546503) (lf 109962102112284) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 837769590141796380) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 950349691261059092) (lf 1728715) (lf 1728715)) (node (lf 17114816755) (lf 6936714440123032567822) (lf 17114816755) (lf 17114816755))) (node (node (lf 810742502000967812) (lf 6641512492847125954576) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551866551) (lf 8855274911780210950174) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443580645) (lf 1071972721737187378) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 8781415881189735350308) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 8560081973902582349860) (lf 90117)) (node (lf 1368103) (lf 7600743184681767469072) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 9298059819944828796958) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 950367286131720252) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209030) (lf 3408193) (lf 9445615764733333897258) (lf 79791760605869320014209030)) (node (lf 846773498580123812) (lf 7527172381168909221904) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1044945627757707400) (lf 9371846803936382615596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497500845) (lf 8781388844198808289288) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361882121) (lf 3178869) (lf 9445795918614033694780) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 7822320290746845429784) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 132505178579145) (lf 9372026955618059157562) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107210014896) (lf 1153002877057400844) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1677893641) (lf 113262784528412) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 1080963973643681820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056347) (lf 950362885400789012) (lf 2056347) (lf 2056347)) (node (lf 9372081034555501134010) (lf 6936741461720796839950) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1204363) (lf 3293461) (lf 8707718976887310499876) (lf 1204363)) (node (lf 26940786647049) (lf 1134986279256293392) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 810742494416699432) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1062965523690389572) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3391821) (lf 9445579739234849751088) (lf 5033517067)) (node (lf 12819194023) (lf 9372080975723843518480) (lf 12819194023) (lf 12819194023)) (node (lf 59928551661581) (lf 8855274923874838855732) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 6567833598545164107784) (lf 17114718443) (lf 17114718443))) (node (node (lf 114361021636744) (lf 3383707) (lf 9445831958406169002064) (lf 114361021636744)) (node (lf 12148170901) (lf 9372080980121890029592) (lf 12148170901) (lf 12148170901)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798452) (lf 846770192460890124) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12550627467) (lf 918841536971112478) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 927853678659469340) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1040479) (lf 950373881590972452) (lf 1040479) (lf 1040479)) (node (lf 139104127525053) (lf 8560145012202737745934) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 7674638259462424887334) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 1080943082922639376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172895966150788) (lf 1135009369000722472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742763) (lf 1099009165123027054) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 9445777897618454413360) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 6715326495137909162008) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556239) (lf 7527109351664846848054) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695729) (lf 8707709954294892953608) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801187861) (lf 878304191582781456) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680279) (lf 102258474024988) (lf 34638307680279) (lf 34638307680279)) (node (lf 974937) (lf 1062965519663857672) (lf 974937) (lf 974937)) (node (lf 2023667) (lf 1044932977064558604) (lf 2023667) (lf 2023667))) (node (node (lf 855771350710796430) (lf 1135014320695902262) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107741) (lf 810734797835272222) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1153037514224697382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153061709118619838) (lf 8707655917696434176020) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 10134610055) (lf 3326259) (lf 9445777892120896274470) (lf 10134610055)) (node (lf 59927477755949) (lf 7822230214356251344912) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135164195684672269221896) (lf 8855247897879028072492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792233005) (lf 7674485120582419595272) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955787) (lf 3178861) (lf 7674728343549600366652) (lf 113810124955787)) (node (lf 32439284441139) (lf 8855211858086892765208) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434569) (lf 9298086854736732602422) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074449) (lf 8781713103371979554824) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087250813060) (lf 1135014318682636312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 100617327796375) (lf 1135001672419213340) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 950340894765252622) (lf 5973286937) (lf 5973286937)) (node (lf 2007273) (lf 1071971067906097164) (lf 2007273) (lf 2007273))) (node (node (lf 29140078370853) (lf 1080980471888609364) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 8855247890182446678046) (lf 4228341791) (lf 4228341791)) (node (lf 7315726437) (lf 1044951123838697520) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 7010510435711887654948) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 6936777502612443775012) (lf 155655)) (node (lf 88859811120682653817520134) (lf 9371630615761105649680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228358193) (lf 9298077834343338311710) (lf 4228358193) (lf 4228358193)) (node (lf 9003074085041038983332) (lf 1062952873400885308) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370119) (lf 3547567) (lf 9445831937515448074282) (lf 110511187370119)) (node (lf 1062952877763674276) (lf 8855355968876922372112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 9371864818334892130348) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368015970476) (lf 6567788562548890320904) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3288473609) (lf 3252619) (lf 8560226103384309628990) (lf 3288473609)) (node (lf 33538661834773) (lf 8855355973274968883224) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178579089) (lf 8855392030659290234956) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818463007429755056) (lf 846766893925957644) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268893321) (lf 131952334995484) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559963) (lf 918836583665713180) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389369941) (lf 1044951121959649300) (lf 8389369941) (lf 8389369941)) (node (lf 70926889492541) (lf 6936768483318561112078) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597587) (lf 3178789) (lf 8707800041680603316260) (lf 1597587)) (node (lf 1400875) (lf 6641539514444890226704) (lf 1400875) (lf 1400875)) (node (lf 46734412128261) (lf 1135001672419213352) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960348811304) (lf 1044951125986181200) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13624500363) (lf 3359055) (lf 8707746005082144538672) (lf 13624500363)) (node (lf 16040583339) (lf 810731499300290584) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114897932) (lf 7822338320538517733428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 8560081958509419560968) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3506559) (lf 9003083094431732973676) (lf 12013707411)) (node (lf 134702322573461) (lf 819741997224149020) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 950337595827666952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662517) (lf 1062942977795899404) (lf 16443662517) (lf 16443662517))) (node (node (lf 4093878293) (lf 1134996726899245086) (lf 4093878293) (lf 4093878293)) (node (lf 4094124077) (lf 1144026463994478620) (lf 4094124077) (lf 4094124077)) (node (lf 1802448) (lf 1098994318561935396) (lf 1802448) (lf 1802448)) (node (lf 9445872513899808129212) (lf 8707908115977032499214) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 7010609516003201613862) (lf 11074183301)) (node (lf 26941055131661) (lf 6715389541134645952528) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302181895) (lf 954875276826345512) (lf 5302181895) (lf 5302181895)) (node (lf 15906726091) (lf 738665108095467528) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3490139) (lf 9445804919216218685488) (lf 1171471)) (node (lf 7583703085) (lf 7600770210677578252312) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 9371783759039157452854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084153393) (lf 7674701293364533772296) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 83418980840616371454885892) (lf 1144021517400522768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437512784544503578646) (lf 116553870016540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974919) (lf 116008409006092) (lf 974919) (lf 974919)) (node (lf 17114783987) (lf 1044938474622779404) (lf 17114783987) (lf 17114783987))) (node (node (lf 237593) (lf 954870335869190202) (lf 237593) (lf 237593)) (node (lf 103916399665325) (lf 954849988058611742) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876163) (lf 950363986388828202) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 9445534687845413175316) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 8707655929791062081578) (lf 13356032135)) (node (lf 59926403915789) (lf 6863008529720864587792) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 7527091331768779194412) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016824881924623227781164) (lf 7674512142180183867400) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1187857) (lf 3342701) (lf 9002893916859104002108) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 7527091320773662916632) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388905489) (lf 9371900852629469298742) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507191877809) (lf 738668406630367244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691175943) (lf 107213926793244) (lf 3691175943) (lf 3691175943)) (node (lf 1499289) (lf 900818886352863260) (lf 1499289) (lf 1499289)) (node (lf 680011) (lf 950357387439915022) (lf 680011) (lf 680011)) (node (lf 8523849851) (lf 1099005860212703244) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274378863047984037892) (lf 1144046259834699888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 7379517371482252951582) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 846774592051052594) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 8781397866791225835556) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 7231970443788607258660) (lf 1106053)) (node (lf 15503515783) (lf 810727101253779472) (lf 15503515783) (lf 15503515783)) (node (lf 1056831) (lf 9298086841542593069086) (lf 1056831) (lf 1056831)) (node (lf 7449927719) (lf 1098994320172548156) (lf 7449927719) (lf 7449927719))) (node (node (lf 900799099506311300) (lf 3260741) (lf 9002812845468741419056) (lf 900799099506311300)) (node (lf 11879669903) (lf 8855364976076177129488) (lf 11879669903) (lf 11879669903)) (node (lf 13893197963) (lf 9371900847131911159852) (lf 13893197963) (lf 13893197963)) (node (lf 69826572574799) (lf 8560036922513145774088) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059465) (lf 3375485) (lf 8707908152260916215888) (lf 114908697059465)) (node (lf 64324987412501) (lf 8855364980474223640600) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 9372081008709192351820) (lf 16174948497) (lf 16174948497)) (node (lf 16443662515) (lf 1044925280483049484) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959660571) (lf 138546787147804) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 1135009369000722460) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 1153037513016737812) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 8707655914397899292686) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 8781695104366632828964) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 7526983229984559317008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 117111747322053) (lf 1135006070465789992) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257865) (lf 1062977069569114216) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932939) (lf 3211601) (lf 8560226095687728234544) (lf 42333143932939)) (node (lf 16040386703) (lf 918817891967795224) (lf 16040386703) (lf 16040386703)) (node (lf 130306960662733) (lf 8855364995867386429492) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856946225) (lf 6936777487219280986120) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 89619861569552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148056213) (lf 927828389891653660) (lf 12148056213) (lf 12148056213)) (node (lf 121510330671253) (lf 950352988990685192) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549813) (lf 882802288551657484) (lf 16980549813) (lf 16980549813))) (node (node (lf 85837127663780156267462668) (lf 112163272884264) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 1144027563506122780) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 950362886608748582) (lf 843877) (lf 843877)) (node (lf 70927023726655) (lf 6936714443421567451156) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 8707709970787567370278) (lf 1006706695)) (node (lf 59926403964965) (lf 7600833256674315042832) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893165191) (lf 1144027563506122792) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 882780298318807048) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593097067841052682) (lf 3195235) (lf 9002857882564526833714) (lf 9961593097067841052682)) (node (lf 62125695639569) (lf 9371657641756916432920) (lf 62125695639569) (lf 62125695639569)) (node (lf 936862535504150670) (lf 9371846809433940754486) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225898279995991998988336) (lf 8560226073697495678984) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108257235077) (lf 107212584484888) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388631) (lf 810742494416699420) (lf 12282388631) (lf 12282388631)) (node (lf 2023635) (lf 116010288283660) (lf 2023635) (lf 2023635)) (node (lf 17249001717) (lf 1153024867290284044) (lf 17249001717) (lf 17249001717))) (node (node (lf 319523) (lf 1144021520219095098) (lf 319523) (lf 319523)) (node (lf 103916332548268) (lf 6715389548831227346974) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892547) (lf 1062965521945559082) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 9002857866071852417044) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 22541666230281) (lf 3440955) (lf 7231970447087142141994) (lf 22541666230281)) (node (lf 130304007577771) (lf 7822239221555506102288) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 7527109346167288709164) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 6272631650169745866760) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898509) (lf 3285391) (lf 8781587031169715273788) (lf 44531361898509)) (node (lf 102816619602099) (lf 9371765728147973521432) (lf 102816619602099) (lf 102816619602099)) (node (lf 12396716465226405969936) (lf 9371846811632964010042) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347153) (lf 855761998686830604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282175639) (lf 107214597963804) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399027) (lf 1080962874132037660) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810635) (lf 1044951121556996110) (lf 1810635) (lf 1810635)) (node (lf 16980599027) (lf 6493920524759159963662) (lf 16980599027) (lf 16980599027))) (node (node (lf 125906229502117) (lf 5829855753602429288464) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672799) (lf 8855256897381701435422) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564517) (lf 950373882530496562) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 7674611236765148987428) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 8781496945983028166692) (lf 1597573)) (node (lf 57727112241189) (lf 918813493921284112) (lf 57727112241189) (lf 57727112241189)) (node (lf 1056817) (lf 9371900839435329765406) (lf 1056817) (lf 1056817)) (node (lf 16040911047) (lf 1044951124778221630) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3408201) (lf 8560136023695180660784) (lf 1138699)) (node (lf 16040468647) (lf 9298113855443775946768) (lf 16040468647) (lf 16040468647)) (node (lf 44535388921869) (lf 7527091336166825705524) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 9445480638052814864392) (lf 16175194347) (lf 16175194347))) (node (node (lf 114358941237384) (lf 3473789) (lf 8781713142954398154832) (lf 114358941237384)) (node (lf 64324987297813) (lf 9298113859841822457880) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 9372026966613175435342) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 1153011673150554124) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 878300893987373086) (lf 10671579283) (lf 10671579283)) (node (lf 7010609527555859234970) (lf 954873077803057180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832804045) (lf 950357388916310052) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719037) (lf 8560136005003482988558) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 9445831934216913190948) (lf 2483134469)) (node (lf 15772000427) (lf 9371657637358869921808) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172896167502018) (lf 927841584031383592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145161) (lf 1071986467847127148) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217707533) (lf 3424597) (lf 9445669811227397324848) (lf 42334217707533)) (node (lf 1071961176731369614) (lf 1134990677302804504) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1062970472298815690) (lf 9371900851529957670964) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 70926084202545) (lf 7010609499510527197192) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 29139004497941) (lf 89619861667856) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 1144001175226662940) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 950363984107126792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664330421) (lf 1071953475719790604) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421510402190) (lf 918841538581725238) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094074925) (lf 1135039055815114780) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 1044951123167608870) (lf 876647) (lf 876647)) (node (lf 115457138711701987074490430) (lf 6936741465019331723284) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 9597689991) (lf 3195187) (lf 8560145025396877279270) (lf 9597689991)) (node (lf 33538393350181) (lf 6715425569931664982032) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 1144046255204073512) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 1152996279987568648) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671497359) (lf 3178857) (lf 7674701321951836094524) (lf 10671497359)) (node (lf 16174686381) (lf 6715389545532692463640) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 9298077847537477845046) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 9445669789237164769288) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954846693886673028) (lf 918841536568459288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577454263) (lf 918828887084204060) (lf 16577454263) (lf 16577454263)) (node (lf 2023575) (lf 116011630624780) (lf 2023575) (lf 2023575)) (node (lf 2105591) (lf 1044942872669356044) (lf 2105591) (lf 2105591))) (node (node (lf 1368227) (lf 1144026468625399884) (lf 1368227) (lf 1368227)) (node (lf 1135011022429913260) (lf 7600833264370896437278) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1990851) (lf 950357389721616432) (lf 1990851) (lf 1990851)) (node (lf 2105599) (lf 9445831925420820168724) (lf 2105599) (lf 2105599)))) (node (node (node (lf 79790579942186610048679940) (lf 3244349) (lf 8781496949281563050026) (lf 79790579942186610048679940)) (node (lf 103915728511141) (lf 7822257235954015617040) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 7527172396562072010796) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091597) (lf 7231862342004387381256) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3288473615) (lf 3441009) (lf 9003056046445689634876) (lf 3288473615)) (node (lf 133603213598867) (lf 8855274908481676066840) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858284177) (lf 8855392020763685584954) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419314353) (lf 846758097832804364) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12282224791) (lf 109964249595932) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115739) (lf 900819985864507420) (lf 34638576115739) (lf 34638576115739)) (node (lf 2056403) (lf 950350790772703252) (lf 2056403) (lf 2056403)) (node (lf 17114816747) (lf 7674584203072756809742) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026919682631049378) (lf 6715299469142098378768) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819325087) (lf 9297996769550045495326) (lf 12819325087) (lf 12819325087)) (node (lf 15638241477) (lf 1098994319501459506) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 9445498667844487168036) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 8707655926492527198244) (lf 155653)) (node (lf 10846928731713944436742) (lf 7822104113566684741648) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140200551833759) (lf 9371846796239801221150) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443547845) (lf 950373883201585212) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869320014209028) (lf 3440961) (lf 8707800044979138199594) (lf 79791760605869320014209028)) (node (lf 8707709976289488486564) (lf 9298059812248247402512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249747592) (lf 7822338316140471222316) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298240007368016167116) (lf 9445471630853560107016) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3288473613) (lf 3277173) (lf 9003083068043453907004) (lf 3288473613)) (node (lf 8929061901273685835922) (lf 8855337958876459368472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912724066449) (lf 9372080998813587701818) (lf 114912724066449) (lf 114912724066449)) (node (lf 8892402629997261095088) (lf 747687700647411724) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573011789929414664) (lf 116559171977244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550600218) (lf 1135007169977434140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867216195738) (lf 950363984912433172) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2072701) (lf 7674611224670521081870) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3326229) (lf 7674728330355460833316) (lf 1335435)) (node (lf 57727649128485) (lf 1143993478645252112) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 819749693805658152) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 1071972722945146948) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3440973) (lf 7674701315354766327856) (lf 11476787339)) (node (lf 11476983951) (lf 711652306021744664) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939109294114947140) (lf 9297996781644673400884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 6936768480020026228744) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 3408255) (lf 8781713156148537688168) (lf 1204243)) (node (lf 16443154611) (lf 86864103194652) (lf 16443154611) (lf 16443154611)) (node (lf 64327403610133) (lf 9372081028500401651824) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 855777391849848844) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 837756402512576650) (lf 927848736225869854) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 954875276826345500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778271) (lf 1044951123033391140) (lf 778271) (lf 778271)) (node (lf 9445872513900345131228) (lf 8560172033800502018062) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 8560081975002093977638) (lf 10000343173)) (node (lf 1417261) (lf 1134986279256391696) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1144016568389681192) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 1153052360651571310) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017453136398098442) (lf 3359067) (lf 8781713125362212110384) (lf 81000834017453136398098442)) (node (lf 26941055115281) (lf 6862900447727854010392) (lf 26941055115281) (lf 26941055115281)) (node (lf 61028197523471) (lf 7600896327959819272246) (lf 61028197523471) (lf 61028197523471)) (node (lf 70926084186161) (lf 8781496930589865377800) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83417800140907063963435012) (lf 918841536031588368) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65425170161715) (lf 109955994943516) (lf 65425170161715) (lf 65425170161715)) (node (lf 729111) (lf 1071972718918615048) (lf 729111) (lf 729111)) (node (lf 2089207) (lf 855787287454646284) (lf 2089207) (lf 2089207))) (node (node (lf 253981) (lf 1144021519950659638) (lf 253981) (lf 253981)) (node (lf 68723570810909) (lf 819741997224230942) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 950356289807319082) (lf 1892581) (lf 1892581)) (node (lf 1153061709118554302) (lf 9445525680646158417940) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 9445831935316424818726) (lf 11208351879)) (node (lf 59926672416781) (lf 8855247882485865283600) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754491495030974873608) (lf 9297969755648862617644) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 110016824881924623630630956) (lf 8559928836122088685576) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671480967) (lf 3195245) (lf 8560172059089269456956) (lf 10671480967)) (node (lf 63225610018867) (lf 9297933715856727310360) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535523123217) (lf 9371873831031705026614) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192074417) (lf 9003074032256896827400) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 89620801110044) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1144008871808172060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 950349690858405902) (lf 761931) (lf 761931)) (node (lf 2105577) (lf 1153035862406725644) (lf 2105577) (lf 2105577))) (node (node (lf 55528357437477) (lf 1144030866671910996) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 9297969747952281223198) (lf 8523341883) (lf 8523341883)) (node (lf 7852597349) (lf 1062965522348212272) (lf 7852597349) (lf 7852597349)) (node (lf 2105585) (lf 7674593222366639472676) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 9002812838871671652388) (lf 155659)) (node (lf 10847144912192639614982) (lf 711647907975233552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 516157) (lf 9371864810638310735902) (lf 516157) (lf 516157)) (node (lf 1892455) (lf 1062965523153518652) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 3178821) (lf 6936777509209513541680) (lf 84122371432581)) (node (lf 1062952877965025444) (lf 9298077826646756917264) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893214411) (lf 9298086849239174463532) (lf 13893214411) (lf 13893214411)) (node (lf 9298226494919463764140) (lf 6936723444023752441864) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5435957257) (lf 3449251) (lf 8707800055974254477374) (lf 5435957257)) (node (lf 64325524299827) (lf 9298077831044803428376) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948553) (lf 9298113888429124780108) (lf 16174948553) (lf 16174948553)) (node (lf 1990771) (lf 855774093314916364) (lf 1990771) (lf 1990771))) (node (node (lf 10268876937) (lf 131948912074780) (lf 10268876937) (lf 10268876937)) (node (lf 138001528627387) (lf 927843783054671900) (lf 138001528627387) (lf 138001528627387)) (node (lf 6241820701) (lf 1062965520469164052) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 7010555459613533536270) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 8781587017975575740452) (lf 7158066364012550996100)) (node (lf 10994520700901422022666) (lf 6715326490739862650896) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 97926681079912863791333380) (lf 1144008871808172072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960214593576) (lf 1062965524495695952) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 909820593553129611) (lf 3408207) (lf 8781532981377116962864) (lf 909820593553129611)) (node (lf 16040419471) (lf 819738698689249304) (lf 16040419471) (lf 16040419471)) (node (lf 130306155323595) (lf 8855355988668131672116) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946281) (lf 8707655911099364409352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403111059) (lf 3539327) (lf 9445804952201567518828) (lf 10403111059)) (node (lf 12685058213) (lf 837756396002066460) (lf 12685058213) (lf 12685058213)) (node (lf 102762089264516544363790356) (lf 950340894362599432) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 1071950177184858124) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 4093878285) (lf 1135014319085289502) (lf 4093878285) (lf 4093878285)) (node (lf 4094124061) (lf 954876376337989660) (lf 4094124061) (lf 4094124061)) (node (lf 2097372) (lf 1153037514090479652) (lf 2097372) (lf 2097372)) (node (lf 9335178535360133824700) (lf 8781713106670514438158) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 7231970444888118886438) (lf 13221666949)) (node (lf 59926672416811) (lf 6862963493724590800912) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893181639) (lf 1080976068271767592) (lf 13893181639) (lf 13893181639)) (node (lf 15906726059) (lf 792708304429219848) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789811215) (lf 3318163) (lf 9445831940813982957616) (lf 43432789811215)) (node (lf 62125695672337) (lf 7822131139562495524888) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644900102929432590) (lf 7527172402059630149686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 8560145008904202862600) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980840616371656237060) (lf 83565232750616) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11437512784544503480342) (lf 131948911853596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974871) (lf 116009482878988) (lf 974871) (lf 974871)) (node (lf 16577880247) (lf 1062952873400696844) (lf 16577880247) (lf 16577880247))) (node (node (lf 237585) (lf 1080971125435793466) (lf 237585) (lf 237585)) (node (lf 139100906021045) (lf 1080950779504033822) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876131) (lf 950367284923760682) (lf 1876131) (lf 1876131)) (node (lf 70927023841393) (lf 7231970434992514236436) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1122313) (lf 3506487) (lf 9002803834970951778346) (lf 1122313)) (node (lf 59927477723149) (lf 7379517363785671557136) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595147973) (lf 7600878308063751618604) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091627) (lf 8707529810309797806088) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 3162479) (lf 9445615774628938547260) (lf 9346855575561)) (node (lf 92487031319406406334308386) (lf 7600878297068635340824) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843418129) (lf 9298239977124063477814) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347177) (lf 765690004797243404) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 98966985670684) (lf 10268893331) (lf 10268893331)) (node (lf 1482905) (lf 918833285130780700) (lf 1482905) (lf 1482905)) (node (lf 1007691) (lf 950362884998135822) (lf 1007691) (lf 1007691)) (node (lf 8389615675) (lf 1071986461069115404) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414891845003001860) (lf 1144052854756982908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148511) (lf 7527091324072197799966) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315693637) (lf 950362887414054962) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 9445480653445977653284) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 7674692301558441803812) (lf 1138821)) (node (lf 1035927981061849222) (lf 819734300642738192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 499761) (lf 9371873817837565493278) (lf 499761) (lf 499761)) (node (lf 16040927463) (lf 1153024867290472508) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803497552822404) (lf 3293509) (lf 7010609521500759752752) (lf 900803497552822404)) (node (lf 16040468651) (lf 9298086833846011674640) (lf 16040468651) (lf 16040468651)) (node (lf 15772246155) (lf 9298239971626505338924) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324303) (lf 8707610875103090622472) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114910844559503) (lf 3391869) (lf 8781695128555888640080) (lf 114910844559503)) (node (lf 33538661720085) (lf 9298086838244058185752) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855378520966094717072) (lf 9298113889528636407886) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577880243) (lf 1062939679260966924) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 138551552344092) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276715) (lf 1144016568389681180) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810645) (lf 950350791846445092) (lf 1810645) (lf 1810645)) (node (lf 114852675792889672121417788) (lf 9002803819577788989454) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 9445777891021384646692) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 7822131135164449013776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713432342661) (lf 1144013269854748712) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175145189) (lf 1071984268823871592) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217674763) (lf 3293521) (lf 8707800048277673082928) (lf 42334217674763)) (node (lf 16040583311) (lf 927825091356753944) (lf 16040583311) (lf 16040583311)) (node (lf 130306960629957) (lf 9298086853637220974644) (lf 130306960629957) (lf 130306960629957)) (node (lf 70926084202601) (lf 7674647250169005228040) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1220629) (lf 79169333723152) (lf 1220629) (lf 1220629)) (node (lf 16443154597) (lf 954849988058529820) (lf 16443154597) (lf 16443154597)) (node (lf 134704470204565) (lf 950356287525617672) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 936845484885409804) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 139651063988264) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 1080980466318344220) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 950363986120392742) (lf 876645) (lf 876645)) (node (lf 115457138711704186634747998) (lf 8560027921910960783380) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 8781496947082539794470) (lf 2617319431)) (node (lf 33538124898317) (lf 8855211853688846254096) (lf 33538124898317) (lf 33538124898317)) (node (lf 8486430125394151096454) (lf 1080980466318344232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 936823494652559368) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 3228003) (lf 9445579740334361378866) (lf 87420906365067)) (node (lf 7583703057) (lf 774702701744554008) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656526) (lf 7600977392753112088630) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111225898279995991730552880) (lf 8707800026287440527368) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117110136316053) (lf 878288798956634136) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577388723) (lf 819749693805658140) (lf 16577388723) (lf 16577388723)) (node (lf 1728663) (lf 116010422517772) (lf 1728663) (lf 1728663)) (node (lf 16577896681) (lf 936853181466918924) (lf 16577896681) (lf 16577896681))) (node (node (lf 352291) (lf 1080976073842098252) (lf 352291) (lf 352291)) (node (lf 1135011022429913260) (lf 6862963501421172195358) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1990891) (lf 1071972721200316458) (lf 1990891) (lf 1990891)) (node (lf 17249067261) (lf 9445579723841686962196) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 40133852274697) (lf 3506491) (lf 7674692304856976687146) (lf 40133852274697)) (node (lf 103915460059301) (lf 8855256889685120040976) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147913) (lf 8855274919476792344620) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 6493992579054663139336) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973577) (lf 3342703) (lf 9445669817824467091516) (lf 1140973577)) (node (lf 102816485367955) (lf 7527109335172172431384) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027448525) (lf 9371864826031473524794) (lf 14027448525) (lf 14027448525)) (node (lf 141303419347121) (lf 936826793187459084) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671546515) (lf 102265520603164) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 1135006070465789980) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056413) (lf 1071972719321268238) (lf 2056413) (lf 2056413)) (node (lf 16980599019) (lf 7674512145478718750734) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905692565637) (lf 684626310882066448) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819325111) (lf 9297978755151535980574) (lf 12819325111) (lf 12819325111)) (node (lf 6778560549) (lf 1044951123972915250) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 8560054952304818077732) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 9002857874867945439268) (lf 1204359)) (node (lf 26940786663433) (lf 927820693310242832) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441222253663977520) (lf 9298239963929923944478) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 16040911015) (lf 1098994320306765886) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3424585) (lf 8707709976285125509168) (lf 1006739467)) (node (lf 12819243151) (lf 9371900831738748370960) (lf 12819243151) (lf 12819243151)) (node (lf 59928820162629) (lf 7600878312461798129716) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 6936741458422261956616) (lf 16175194343) (lf 16175194343))) (node (node (lf 936845489248256136) (lf 3506557) (lf 9003074071839315427408) (lf 936845489248256136)) (node (lf 11363464594523139899412) (lf 9371900836136794882072) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1728707) (lf 9372081009808703979598) (lf 1728707) (lf 1728707)) (node (lf 68727329415253) (lf 846767993437601804) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671579275) (lf 819744752982736926) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 1080973869248479260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353237) (lf 950362886474530852) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653533) (lf 8707709957593427836942) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 6936741474914936373286) (lf 4630618117)) (node (lf 102815948431499) (lf 774698303698042896) (lf 102815948431499) (lf 102815948431499)) (node (lf 7822338331541218279556) (lf 1080963973643681832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080992019110461640) (lf 1099008065611399276) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 3473749) (lf 8707908134668730171440) (lf 42334217805837)) (node (lf 1071961176731336846) (lf 1143997876691763224) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1062970472097464516) (lf 9298239976024551850036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856716849) (lf 7231970428395444469768) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 878300893047848976) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 94560953106460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 950367282642059272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298262528114529304756) (lf 1098975073886666764) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 104464276209814) (lf 927848737836482614) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094074909) (lf 1144046255204073500) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 1062965521677123622) (lf 843843) (lf 843843)) (node (lf 141304358887615) (lf 6936768486617095995412) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134560903) (lf 3227955) (lf 8560226090190170095654) (lf 10134560903)) (node (lf 26941055082509) (lf 7379508356586416799760) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 1144052852273938472) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 6493893499862860808200) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124972175) (lf 3211625) (lf 8560145037491505184828) (lf 113810124972175)) (node (lf 16174686353) (lf 7379472332187444281368) (lf 16174686353) (lf 16174686353)) (node (lf 44535523156041) (lf 9371864823832450269238) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107217) (lf 8781695088973470040072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087250813074) (lf 927848735823216664) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282290327) (lf 927836086473162780) (lf 12282290327) (lf 12282290327)) (node (lf 135254024700054) (lf 129756532932620) (lf 135254024700054) (lf 135254024700054)) (node (lf 2023657) (lf 1153029265336860684) (lf 2023657) (lf 2023657))) (node (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 138551150149804) (lf 8855211861385427648542) (lf 138551150149804) (lf 138551150149804)) (node (lf 1990819) (lf 950362887279837232) (lf 1990819) (lf 1990819)) (node (lf 17249067249) (lf 6272640672762163413028) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 79791760533807327459983364) (lf 3277117) (lf 9002857878166480322602) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 8855274904083629555728) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 7600959372857044434988) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091565) (lf 7674584199774221926408) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398543) (lf 3457393) (lf 9445777904215524180028) (lf 44533509398543)) (node (lf 6863008549520194945170) (lf 9297996766251510611992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16174948559) (lf 9298113878533520130106) (lf 16174948559) (lf 16174948559)) (node (lf 132506789224625) (lf 882786895388639244) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159239) (lf 112161125400604) (lf 12282159239) (lf 12282159239)) (node (lf 67624193450035) (lf 918834384642424860) (lf 67624193450035) (lf 67624193450035)) (node (lf 1728667) (lf 950352989795991572) (lf 1728667) (lf 1728667)) (node (lf 17114816699) (lf 8781388847497343172622) (lf 17114816699) (lf 17114816699))) (node (node (lf 1026915284114751620) (lf 6862873421732043227152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325179) (lf 9371783745845017919518) (lf 17114325179) (lf 17114325179)) (node (lf 15638241445) (lf 1153037515030003762) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 6936768495413189017636) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 9002803831672416895012) (lf 548869)) (node (lf 10847144912192706764834) (lf 8855121781696298680336) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114325151) (lf 7822338308443889827870) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 1044938474622967868) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 3473729) (lf 8707908131370195288106) (lf 84122371432583)) (node (lf 1062946280693907620) (lf 9371846788543219826704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1044949476249731208) (lf 8855355984270085161004) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9298240007368016167084) (lf 6272640657369000624136) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435957261) (lf 3309941) (lf 9445804925813288452156) (lf 5435957261)) (node (lf 1482805) (lf 9298059816646293913624) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 9298239987019668127816) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 765702099425329164) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84122774184073) (lf 116561319460892) (lf 84122774184073) (lf 84122774184073)) (node (lf 105016045559987) (lf 1144014369366392860) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810525) (lf 950367283447365652) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 8560054940210190172174) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597579) (lf 3424537) (lf 9445615761434799013924) (lf 1597579)) (node (lf 57727112224777) (lf 711647908646338576) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 837764092583575592) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 1098994320709419076) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624270987) (lf 3457357) (lf 7674728336952530599984) (lf 13624270987)) (node (lf 16040419495) (lf 83565568294936) (lf 16040419495) (lf 16040419495)) (node (lf 100344237589254090412032012) (lf 9371783757939645825076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718415) (lf 7231916385199915925512) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422724115) (lf 3441023) (lf 9445795942803289505896) (lf 3422724115)) (node (lf 99517816152213) (lf 774706000279355420) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045589) (lf 116009483362340) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676543674628493180980) (lf 936842186350477324) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 33537051025421) (lf 954870333990141982) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 1080976068271767580) (lf 1548349) (lf 1548349)) (node (lf 17248788689) (lf 1062965521542905892) (lf 17248788689) (lf 17248788689)) (node (lf 9445872513900345131196) (lf 8560226076996030562318) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074084997) (lf 3244331) (lf 9002803832771928522790) (lf 11074084997)) (node (lf 26941055131685) (lf 1143993478645350416) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302198343) (lf 918844280247222312) (lf 5302198343) (lf 5302198343)) (node (lf 16040960235) (lf 1153055659186454644) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136196747268) (lf 3391835) (lf 9003074054247129382960) (lf 81000834017453136196747268)) (node (lf 62125695672361) (lf 7379409281792660979736) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929465414) (lf 8855274924974350483510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722499121) (lf 9002857859474782650376) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980732527781374738436) (lf 1080971122617221136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437260579116744491030) (lf 112155286634524) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 680007) (lf 1098994316682887176) (lf 680007) (lf 680007)) (node (lf 2023655) (lf 882808885621522444) (lf 2023655) (lf 2023655))) (node (node (lf 253977) (lf 900827140340645946) (lf 253977) (lf 253977)) (node (lf 68723570745373) (lf 918821190502776862) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 950357389318963242) (lf 1925349) (lf 1925349)) (node (lf 1153061708850118846) (lf 6936777493816350752788) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 6936768498711723900970) (lf 13355835527)) (node (lf 33538124849165) (lf 9297969740255699828752) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877768) (lf 9371756731943835041836) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 110016382146554406048989228) (lf 6493920521460625080328) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892837519) (lf 3244397) (lf 8707746011679214305340) (lf 13892837519)) (node (lf 32439284424723) (lf 9371720692151699734552) (lf 32439284424723) (lf 32439284424723)) (node (lf 62127843434513) (lf 8855392018564662329398) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363537) (lf 9445795890026731372552) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3691192343) (lf 107212987154460) (lf 3691192343) (lf 3691192343)) (node (lf 12282405017) (lf 819754091852234780) (lf 12282405017) (lf 12282405017)) (node (lf 1007709) (lf 950350790370050062) (lf 1007709) (lf 1007709)) (node (lf 140753999134952) (lf 1062977062656868364) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 88253503491431971867082756) (lf 1135039060579942512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 9371756724247253647390) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1071972721602969648) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 9445534696641506197540) (lf 548883)) (node (lf 12282290311) (lf 79167521783824) (lf 12282290311) (lf 12282290311)) (node (lf 8657559613) (lf 7822347315643144585246) (lf 8657559613) (lf 8657559613)) (node (lf 7449944167) (lf 1062952873400983612) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 3195205) (lf 7674647272159237783600) (lf 110511187435657)) (node (lf 11879669927) (lf 9371864802941729341456) (lf 11879669927) (lf 11879669927)) (node (lf 15772262603) (lf 9371873825534146887724) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007367613317292) (lf 7010510420318724866056) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44533509398537) (lf 3187075) (lf 8781713136357328388164) (lf 44533509398537)) (node (lf 29140480991253) (lf 9371864807339775852568) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 9371900864724097204300) (lf 14027399313) (lf 14027399313)) (node (lf 7852679219) (lf 882795691481792524) (lf 7852679219) (lf 7852679219))) (node (node (lf 84122707067016) (lf 131954482479132) (lf 84122707067016) (lf 84122707067016)) (node (lf 103916399648939) (lf 954865381221548060) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369933) (lf 1071972719723921428) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 7231916388498450808846) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1089541) (lf 3227941) (lf 9445669804630327558180) (lf 1089541)) (node (lf 10994736881380184383522) (lf 6862900443329807499280) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 97926681115941660810297348) (lf 837768490630152232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145191) (lf 1098994321514725456) (lf 16175145191) (lf 16175145191))) (node (node (lf 42332338626571) (lf 3457359) (lf 9002893910262034235440) (lf 42332338626571)) (node (lf 12819161231) (lf 837753097467166744) (lf 12819161231) (lf 12819161231)) (node (lf 130305886871749) (lf 9298077846437966217268) (lf 130305886871749) (lf 130305886871749)) (node (lf 70926084202605) (lf 9002803816279254106120) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12013723795) (lf 734170311808974864) (lf 9445831974898843418734) (lf 12013723795)) (node (lf 12685058197) (lf 900806791724777500) (lf 12685058197) (lf 12685058197)) (node (lf 102762974726248130400632852) (lf 950349690455752712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549861) (lf 1153014971685486604) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 1144021518340046878) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107771) (lf 1080977167783411740) (lf 8389107771) (lf 8389107771)) (node (lf 17181671632) (lf 950352991003951142) (lf 17181671632) (lf 17181671632)) (node (lf 9445872510601273245884) (lf 6272631656766815633428) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 7674692302657953431590) (lf 13221798021)) (node (lf 33538124898341) (lf 7379472327789397770256) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503794375) (lf 1144026463994478632) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 846751500762972168) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961376916589078724614) (lf 3514795) (lf 8560136024794692288562) (lf 9961376916589078724614)) (node (lf 3288670225) (lf 8855148807692109463576) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 8855337975369133785142) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184976) (lf 7674728314962298044424) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 117108257235091) (lf 89620398440472) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292339) (lf 138546786926620) (lf 12819292339) (lf 12819292339)) (node (lf 103367511432038938879508502) (lf 116009617113100) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783975) (lf 1071960072789655564) (lf 17114783975) (lf 17114783975))) (node (node (lf 204817) (lf 1135009371618508858) (lf 204817) (lf 204817)) (node (lf 139100906021037) (lf 1134993975837786142) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925351) (lf 950373881993625642) (lf 1925351) (lf 1925351)) (node (lf 8658083965) (lf 8560136008302017871892) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 40134925950983) (lf 3359035) (lf 9445525692740786323498) (lf 40134925950983)) (node (lf 97318390292645) (lf 7527091316375616405520) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 8855256905078282829868) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 9445399573259522048008) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973581) (lf 3211631) (lf 8560226102284798001212) (lf 1140973581)) (node (lf 92487031301390908245950482) (lf 8855256894083166552088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 9372026953419035902006) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856721) (lf 792711602964119564) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671562903) (lf 107214463729692) (lf 10671562903) (lf 10671562903)) (node (lf 12215287960) (lf 927840484519739420) (lf 12215287960) (lf 12215287960)) (node (lf 104576584825608356753915930) (lf 950363984509779982) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833403) (lf 1153051255569743884) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044026257412) (lf 1144052856904466556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705591) (lf 7600878300367170224158) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693605) (lf 950363986925699122) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 6494019616045590200356) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 8560136017098110894116) (lf 1204357)) (node (lf 26940786663461) (lf 837748699420655632) (lf 26940786663461) (lf 26940786663461)) (node (lf 8657543217) (lf 8855392005370522796062) (lf 8657543217) (lf 8657543217)) (node (lf 16577798375) (lf 1153037515701092412) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803498022609030) (lf 3342661) (lf 7231970450385677025328) (lf 900803498022609030)) (node (lf 12819243175) (lf 9371873810140984098832) (lf 12819243175) (lf 12819243175)) (node (lf 8634004080183119200394) (lf 9372026947921477763116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291535) (lf 8781397851398063046664) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114910844559497) (lf 3416479) (lf 9003056057440805912656) (lf 114910844559497)) (node (lf 64325524299813) (lf 9371873814539030609944) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 9371900865823608832078) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1071946878649925644) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959644179) (lf 139648916504604) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 918844280247222300) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810637) (lf 950352990869733412) (lf 1810637) (lf 1810637)) (node (lf 114852675792886373586534460) (lf 7231970431693979353102) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 8781713118765142343716) (lf 4630585349)) (node (lf 12550774955) (lf 8855148803294062952464) (lf 12550774955) (lf 12550774955)) (node (lf 125908377215173) (lf 837769590141796392) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789388489) (lf 1099005866588143720) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 24740957921293) (lf 3375445) (lf 8781587024572645507120) (lf 24740957921293)) (node (lf 1071961176731369638) (lf 954846689523630104) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 990906280989769924) (lf 8855392017465150701620) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856913489) (lf 8560090965708674318344) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509587) (lf 107212047613968) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460773) (lf 1080950779503951900) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 950357387037261832) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443416757) (lf 1044931877552914444) (lf 16443416757) (lf 16443416757))) (node (node (lf 4228112399) (lf 927848737702264884) (lf 4228112399) (lf 4228112399)) (node (lf 68723570860077) (lf 1135023662652096540) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 950367284655325222) (lf 942181) (lf 942181)) (node (lf 115457138711704186634616894) (lf 9002749779680795328532) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1543626759) (lf 3326257) (lf 9002857875967457067046) (lf 1543626759)) (node (lf 59927477723179) (lf 9297933711458680799248) (lf 59927477723179) (lf 59927477723179)) (node (lf 1646665) (lf 1144030862041055272) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1044909887320064008) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 3309923) (lf 9445831941913494585394) (lf 87420906365063)) (node (lf 11216124826914660876304) (lf 918817891967893528) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071971074416623758) (lf 7822338321638029361206) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111225898279994892218925104) (lf 8781587002582412951560) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117110136283269) (lf 878301993096364056) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292327) (lf 837764092583575580) (lf 12819292327) (lf 12819292327)) (node (lf 2023623) (lf 116011093688332) (lf 2023623) (lf 2023623)) (node (lf 2023669) (lf 1044939574134423564) (lf 2023669) (lf 2023669))) (node (node (lf 417827) (lf 1135019269370642508) (lf 417827) (lf 417827)) (node (lf 138551150198964) (lf 7379472335485979164702) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925315) (lf 1098994318964588586) (lf 1925315) (lf 1925315)) (node (lf 17249067261) (lf 9445615752638705991700) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 40134926016521) (lf 3522875) (lf 8560136020396645777450) (lf 40134926016521)) (node (lf 130303739125925) (lf 9297978747454954586128) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 9297996777246626889772) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823949) (lf 6936714436824497684488) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854089) (lf 3375473) (lf 8707908141265799938108) (lf 26939175854089)) (node (lf 133603213615283) (lf 7600896311467144855576) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858316945) (lf 7822347331036307374138) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057660081) (lf 1044913185854963724) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282159251) (lf 107214866432028) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 1144013269854748700) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810587) (lf 1098994317085540366) (lf 1810587) (lf 1810587)) (node (lf 16980598971) (lf 6125057700878335901710) (lf 16980598971) (lf 16980598971))) (node (node (lf 125906229436549) (lf 6346364587667236257808) (lf 125906229436549) (lf 125906229436549)) (node (lf 105015911309471) (lf 9371765731446508404766) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906709733) (lf 1062965522482430002) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 8707628904894762926116) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 9445579732637779984420) (lf 1335431)) (node (lf 57727649128487) (lf 954842291477118992) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 9372026940224896368670) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 950373883738456132) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3490121) (lf 8781496952580097933360) (lf 2885787659)) (node (lf 16040583345) (lf 9298239956233342550032) (lf 16040583345) (lf 16040583345)) (node (lf 44535388872717) (lf 8855256909476329340980) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 7674611221371986198536) (lf 17114734831) (lf 17114734831))) (node (node (lf 114361021636750) (lf 3539325) (lf 9445795929609149972560) (lf 114361021636750)) (node (lf 12685058227) (lf 9298239960631389061144) (lf 12685058227) (lf 12685058227)) (node (lf 1990867) (lf 9298239993616737894484) (lf 1990867) (lf 1990867)) (node (lf 68727329300565) (lf 1044926379994693644) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12550660251) (lf 878301993499017246) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 1135017065582231580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 950363985986175012) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653501) (lf 9445579720543152078862) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 8560054953404329705510) (lf 2483200005)) (node (lf 12550758539) (lf 810727101253877776) (lf 12550758539) (lf 12550758539)) (node (lf 8412634141899923931268) (lf 1144014369366392872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 1153051255569743955) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 8781695110963702595632) (lf 80999653353768227677749252)) (node (lf 1071961176328683662) (lf 6346391613663047041048) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1062970472298815684) (lf 9372026952319524274228) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 70926084186217) (lf 7674692286165279014920) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46730922074117) (lf 819744752043212816) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499191) (lf 98959536488476) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 950373879711924232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1153018270220419084) (lf 2023543) (lf 2023543))) (node (node (lf 104464276209806) (lf 1080963977066709046) (lf 104464276209806) (lf 104464276209806)) (node (lf 8389107765) (lf 1144052852273938460) (lf 8389107765) (lf 8389107765)) (node (lf 942187) (lf 1071972720931880998) (lf 942187) (lf 942187)) (node (lf 1153061709118619886) (lf 7674638249566820237332) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 9445669805729839185958) (lf 11208302727)) (node (lf 59926672416805) (lf 7527082309176361648144) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 6862999537914772619308) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 6936615357632695353352) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892722831) (lf 3309929) (lf 8707718990081450033212) (lf 13892722831)) (node (lf 131953275011216) (lf 7527046284777389129752) (lf 131953275011216) (lf 131953275011216)) (node (lf 62127843434573) (lf 7822347328837284118582) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107185) (lf 9003056017858387312648) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230218758660702340) (lf 954870333587488792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577388711) (lf 954857684640038940) (lf 16577388711) (lf 16577388711)) (node (lf 5973385289) (lf 130856044576780) (lf 5973385289) (lf 5973385289)) (node (lf 17248985321) (lf 1044949469739221004) (lf 17248985321) (lf 17248985321))) (node (node (lf 1466531) (lf 1135020368882270286) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 9297933719155262193694) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 950367285326413872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 6494001601647080685604) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 9445579735936314867754) (lf 79791760605864921497911300)) (node (lf 130304812916909) (lf 9297996761853464100880) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249747652) (lf 8855337969871575646252) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057627309) (lf 8560027915313891016712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140957193) (lf 3482023) (lf 8781713131959281877052) (lf 1140957193)) (node (lf 8929061901273753084066) (lf 9371783742546483036184) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027448465) (lf 9371900854828492554298) (lf 14027448465) (lf 14027448465)) (node (lf 141303419117745) (lf 936830091722391564) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6715326495144419672198) (lf 112163272884252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 927841584031383580) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056395) (lf 950356288330924052) (lf 2056395) (lf 2056395)) (node (lf 16846315707) (lf 6494001589552452780046) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026919682161262724) (lf 7379382255796850196496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140200551866527) (lf 7822320294045380313118) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443613413) (lf 855787288863948860) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 7231916400593078714404) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p32028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128c2f6916092070a0475f83db1d52105c3f8c7611db51fb60ec8307230a1fb41b88c29048a46540ff801722ca3b643f8890304ee0a0475a8e9f06ee3afa8b2c30703b246540ff804b1cd639540178c29048a46a4767841f230a17c418c8ebf04ea0a0474f8ed5234e027c2518231230245928cace551852091430191951d3e0f6c75485fd1da63b5436191a70bc20c1c8d48ecf230a46c604f84a322c3199c47187e98fd2210c1184c29860e0f6c75481d903f6180c76a9161185146be3fe88eaa34b243c41b518583aa3a7c18381d9230a4654301827703f546160eb8eb503aa3a7c0ec8245230a07e28cac7f11852469476c47ed860e0f6c75481d90fda09140fd91678c063b548b0c2651ca91fb618391a91d9e0f6c75481d922c2180c0fd81ff050209dc00b801b005e012c75f8e551d3e39ac04f831906163b6475a871306020cfc1a891951d22210c42287e90fda20e48b3821f235b1d8c7695161860e46a4767841f03b23b543f88ed90bd6469c61491a51d3e45840ff802f00963954735809f094645948d5d181046545863f88ed91852469474f91a71daa17ac18391a91d9e0f6c75485fd1da61b0c72a809f0946458411951a983b2013c30481fea2bf17ac20f803d094610c4390866898533b5418383db1d5207648b981fb1d9e17f47698e5509721b0c2518c8722be30a41598704a34f1fc476c8ed507b63aa432086431dae3a7c8d291731d9e395425c82ad0946457a8d2c30703b209d475f830d06323ad4735804b025607fc2e4823706051fc676a830707b6076430381fb03fe005c017804f0096395476784b91cd61fe43f886431d3e09d475f830b1d6a08dc48147f99daa3aa436186c51da61d7c76d47f19daa17b4251841f060e0f6c0ec866711ce23a43f887f91122204421881430282031c04f8e9f04ea3afc1858eb50e260c043b1876106d61c2c58551a38412016473151a18fe220ea46cc5c30ffa23628cfc42300ce133c30dc61b08a945a68b48e9ea33b190c117519b8d0a466632491978c9616128cac3db232a3aa2427c837121e213a8c2ce55002a0f6c75481d904c2099475f8ed5071e46128cace55013e092c1165167883e081c2d9860d0c2645942ef8ed70946191c76a43dba2ce0f6a8c9c8392323244442242eb824e0baa8c7c09f046a18fc32286431dae3b5436f918d8f421a1a3fac7f510bd462e8c08808a31310840278609087d461e210804f0c1211028c2c64d0485460e3fc8822a303243c421517b8c9a1a228bac839097f244442d400b83ae002c02882ef067e085225cc4bf0ae612e28b3c1d904fa09ec1378ed51d7e395474f917522ce3b3c30481ff22ce3b3c304827d1daa09ec75f8e5504de3a7c8ba8643048a0c1c1998e6b22f60c8475a517f91d245f64668810a2f700e40d78421013e07541bb81270466210c3f48809103a031c0a584990a46110a8b3ce5504de3a7c04f827d1daa190c0ea827b1d7e09142f684a3007a459c8bd8eb506ee08cc42187e91012238c0638669035e1e34735833b1db145ee01e841f064e0ca47358ed9035e14a4063843122f320348bbc90b1121459e72a803d04fa3b5425185ed083e09ec75f826f1d3e45d404f864303aa09140ec81ff0b92181c76c878d0cd2238c47387e90fe2210c448823308620dc41bb85291d6a459c7355175813e190c0ea824503b2005c017804f03e2012c7678e6b083e17b425181af018e202440687e90fe2210c448823308620dc41bb85291d6a3b64481c71306050f6e0ec91731d9e240c017804b1caa39ac1ed81fb060e0c8419a832d1d6a3b6475f81d7024e1c3c29481af029645d440e43db809639ac72a802f002e107c0ec85c90bc217f4301860703ee3b4c76a8ed9094614a4218888d11221fa43f888371086234440688e722ee3a7c0ea8643013e096411980c70cd20dc40d7878507b63afa8bbc29505260a3c76b8e631d221904307805903a6170c106870f067e0c0475a4903a2e63b3c0ec81f903fa0c1c1998321066a0cb42f086031cd63ad476c8ebf1daa049c29481d70e1e1e34393890322eb1fa442c82f106ee0dcc74f82911d9545ce0ec804f0c1207f28b8c8e722df242c417516d8bde00fc0f7516b8ca602ac1215169871e3afa8b3c12b060530a6748821f18514596404888d018e050c21851638fe223542e151618cce210c48788e2a2bf39541608e63023a03c4528468f8b2a16aa345c68b0b8e1a3a8aec1d500b208228adce7d1d7e0c547354fb5a2b63ed418c9016a2b70c5c18d8fcea2b301543088208a2af046c73e8e631d3e395476580ef04a206dc51451558a1e16aa8a9c51b0ab939fe10f82171cfd45463f285aca29f11b42ae4d599ab215728a6c3a30f021dfc2ef514ba276070c8a4c19d0059082e308820aa28f108429a8605088518b648b88b88c5718b42d9862a894f122c25348b1892613623ffc7ff116133ce1fd840719e533fe2038cfea28b113426b5143889a13e426951418efa1f1289fc5011167165c2d443b183260ec41c144f388b610b4279839d911e2444459439b873a160c1cd513d8c86199289dc1750336070a340c6710d02177a89cc19f037944de1f082e3069544d635b86b121ed44ce76b8ed50d663aa2898c1d506ea08ba787c12b060139ee0e881ea9ca739ec01d80351ca539ee78780311cf5) (ReplayFast.packedGroup 6 0x398c05087aea3db2f0c1a881df042944c63229130a38f3aa45e1802306a20a9c15282a31d9647b47698ea91dae1ae473181df07b639f418f82ff05fa1754389812b04863b64735827906361c148e38e5480470d440ef83db1cfa008c04d82fd06460c7c7358ebf007e096c29a882b105e243c4858843101a1ebc74f82a51cc639548f1c1af23fd1ebe1ed8e7d04b607441188c2f0c8a0dd43d78ed697873aa41ed8e7d03a22f0c487882b23e645948dcd1bf03d545961ed91e31cf914d60ef83db1cfa07441d3825b23723b64192871322ca3b542f781e903d6456c01780431e1e04ac767853506d6057a8b2c1df0e26459419283db1cfa074469f85ff23ce079c0f5915b0bea17a47878ecf1da60d54210804d0a6a453c22051e787b639f48dfc03b1ca946e60e885f3062e07a25e1ce911d520f6c73e81d1106e210c8f38bc3060e0c8c18f83251cd63afc76c825b23723a7c8fc83751d9646fc3c48edb2402474e76b86130c8a474a900c2b50eca398c769861122b946fe1ed8e7d03a200fc0f3883111e624142f991f7046216fc39151b987b639f40e88ea91d7e096c01f81e7105e242c4068e5523720f6c73e8ea91d7e096c01f81af237e47fe04e80f1017d479e421883707b639f40e8833f23ce08142dd86130012016476b8e6323e608c41568e9ea3e70f6c73e91ef84ba39525e1ce911d52077c1ed8e7d17860bf48f983db1cfa0dc40e891ef23f3210c41b822f045a16ec0048208a3e30e548dc51a786e20f6c73e81d1233a47ba5e1c8431d52077c1ed8e7d03a2008c00b802b024a04c4097812b1cd600fc5e191f105fe17242ea870d0e2e1c543898ed90be60c6c0f6882f1062242c47988e7104224148fa91f90486469c75f82791daa47fc393878507ad47fe1ed8e7d0be634fc29185291d9e1104221914f09323b4c3618666a34f0f6c73e831b0be647fc76a878d234e19a28ffc3db1cfa0c6c01f8d3f1caa06bc0a585230a5247f676791fb8fda110a8fcc3db1cfa07444218e9f046247de04f8e54a3eb0f6c73e8245048e090c74f51f187b639f48f891f384b6091c8b451f186e20f6c73e81d1045e47ba5e1c3db1cfa210c41b8e911d5207442dd82070412002402c8e6317860dc461791ef9d3e0e548f4c38f23da3b2a617c1d1048e08b25e1c63f07b639f40958e6b025e04c40118ea903be0bfc3898ed9063647a476a8c2f23de3a7c3228ed7056a3b2c1f681bd178547be15482431d9609e48f6c40b1d7d47ae3558684a3d3190c3208e9f055a3b5a8f3c3db1cfa074419f83511d22085c103436390560f6c73e803b03a20d8c0f791e38be617a48d68ed8a2cb0c941a9812f06010d8e1b18e9111c6223441583db1cfa00ec69f830722ca3b5432185ef1cf6086c76991df1db20c4418d915f1d6a39ac76784210bf601343ae87651db61e1c3348499087e453c1a9818906dd477e74883db1cfa20ac01d85ef23be39ea8b2c3db1cfa459476c91e31cf647962f491aca3c70f6c73e91df843646b28b2c3db1cfa17cc18b8e7b1d7e085c13f8ea886c720ac1ed8e7d007634fc0ed91651da618648ef8eb506c60c1c3b18ed9063639ac1a882151e1e01a403591e18e2a15723aac6d90c790d8e30c81db07b639f40e88d3f03de17842f785f30bea3b5476c8ecf0e2610842ef866f0c7a1d548a7836300d208528efd1651da620ac1ed8e7d007607448ef81ef0be647728efd1651da60f6c73e831123bb1d8c76c516591c620ac1ed8e7d007607442f48e7b03de0894754890904fe3b548b286ad05363b5a8ebd1d71d9d4596321830703b60f6c73e8d3f0cce19948b284991d9e475c75a835106de1d5c76c831b0f0e39ac76d8f0f03121d6c2e8855d23b701ac10a475786a2076c389875706020074097821523b3187c2ae51d787b639f418783111cd63b648eac04d228d242618381db07b639f475f915b06120c5c75a8ed906a21c4c78747fd8ffa24220d0c1a3034200b28e9c1d5106e210c10480090461202e488880aa3a33b543c68668a39f211c8d0915ca39b191476b47e78fce00428e5c1a1073d47263f58010a38f04740788a64a38b1c4c76c51c38c061a1a8e0c1d3040e08241a080591d9646fe1548e62a37b183c8ddc6b90c4d459e20f85f10a5210c23f6c4b5095e16121edc3db1d5207643f6824522ce07ec72a8261065a3afa8b3c7ed07b6459c75451b988163b2a42cc90f10b146de393814b120f460c48351a78e4e12648d351b58c82183c8d9c66511a3170c471890f11a11ebe1588eca8f4f1e9c2ba87ae8fdb1fb475f83db082a3aa28d8c105017d469e291852908863b3a8cac0670ab94616210844298c301ac2ae4c29883e10c439387f9912623cc48247ed865a1fe476c87ed07b63aa48d48ecf0be230a42fe86031da63b543618e550972128c63082751d3e459632181d5236130a63fc8ed923523b3c2f8841f03b207ec0ff8275050200bc0258e9f1caa3b5473581d5013e190c2518529046210c4421890f11191fe60ec86070ff230a475f833704ea07ea8b0c80b12222142614c7f91206181c13b81d91852395476a87ed009e07c40258ecf097239ac25181af16d9240e30381d912051fe630381d90ff2240e19a81fa8ff30f6c48187f9051130a619a81fe8ff33a7c4818ed50c860f6c3fc81d5066e46a472a8ecf013e)) (q (ReplayFast.packedGroup 6 0x19ec2c287c305be123407586a901863b5c4048645235522564668894a2b70f6c73e825104ce45a2484c37107b639f40e880c7101a2024485890f105e210c0f789051d7e0e3c1168e9e85f7027c04e8e9f0526398a138c24106e2008c138824504fe09cc1d08e9f1caa027c17d8908978706b41e4490583be0f6c73e8307062e471418042fb87b639f401d80231d7e212c4668811035a02fc14e80ef1cc509c61388241071e3afc32683950262008c0ef83db1cfa0744147829505263a4476b8e630c26016417d86890b92178430085f706023b3c76983070086086c0f682090f83469441542fb9d961bd42078eda84e30f6c73e8e9f0eae09c401780131d3e09041b880230f820e8448282fb1056243c421890987b639f40e8829f239a08ba17dc13103be0f6c73e81d105f63b4c2fb86890baa0c043b183071db217cc0f7490587b639f40e886f10dbe3b4c76b82fb0c8a208e415890f108608ba3e0c1310482008c0ef83db1cfa0c7c1c383011d9617242e885d50e2a085434686891d221e7c37886df1db61f047698ed70f66086c61642fb87b639f42f481d1120909c674f8e5507b639f44118ebf049e09041b8802303a200ec04f82710d161bc436f8ed31dae17a4484427187b639f401d88231d7e093c098824106e2008c0ef8d3f0f0a0bec5e186890baa175c32583010b0a0c8c192859d1cd63b6413881ab16bd2f0e098824106e2077c1ed8e7d03a217242f08301060e0c8c0f78e6b105e06ac485887b07910bee04f83db1cfa00ec75f824f03a21bc436f86750cda3b4c76b82fb121319141198847121620bc482c1ef03d624248d14823826209041b8802303be0f6c73e81d1063e0e1c1808ecb0b92175434486ab0de21bd436f8ed31db63b5c3d9860f0c8a395434c825111ea08bc43f884c826309041ed8e7d02622f0c75f838f1d3e1d5e1288e5485f70f6c73e8d3f0bea17a47678ed30fda1bc4344413187b639f40958e6b007e090417d82f502620494015801706e2074469f87571d7e456c4828ed5035646d476c85ff10461e143bb83c910f6242c417881f03de052c2fa852323f9208e1ed8e7d007e074439e87630a463b4c0a585e9104607bc4668832a36b0f6c73e803f03a217cc0f7883111e620840a2818106dd44f62278484920b04ac1ed875722b63afc735824106e239f40e8916d105e242c43d89051db21e340d583c8920b04ac1ed875722b639f40e88e6b22da20bc48588e71d7e0f6c73e85ef04821d8c3b08ed31db61afc3c5913d081e3a7c1ca8eca8eaf0f6c73e812b1cd600fc12082f506e2008c0e88d3f22ca0e3c74f861706363b644828ed5233a211c485882f03d61d8c76987572347086c748490584fe1fa63d083dc8c2f0f6c73e81d1088707bc415890f108608bc116864507a7028476b82a11cc509c669f85230a523b3c30091fa8483008c0ef83db1cfa074430b91a30fd20bfc17e85c90bb61c34389801702563b6473585f3007e0c6c0f7882f1062242c47988e7120a090475f83d307ae09c413f87851d3e3b5439386430a4614a433484431d9d090601183db1cfa185c0ef87e905fe1c4c76c82fd025639ac18d91a304811fa68d1861700460f6c73e81d1236a0f4c138827f1caa3a7c76a8643013e1fa41b151b5869e469e765840d1d7d1b9635586e50de21bec76b8ed51db6184c32087b30d31468e30b8c2f848a2f0c1e98ebe97870f6c5e18e7c8c2f0f6c73e831f1d7e185c5e1c2671ca91ebe02c820c8c2f1ebc1ed8e7d03a20c9476c85f3060e0c8c735803f03de20c44798821105e242c40688e71056243c421831f1d7e077c69f8e55035e468c7488c2f04363b4c1b48305002e00ac092812f0296148c2948ecf178617ec220914f0c2e177a5e1c5c71786110e24c8442a347008c14d8297051e3b5c76591311d3d30be1918e6b063e0f6c73e81d1064a3b642f98307007e07bc415890f106e008c61791a30c260a5476b51a387b639f40e88293234530be72a8843106e3afc1ed8e7d03a23a7c04f823123f216ec1ba915d1d960a747314bc38c7e0f6c73e85f3018e027c74f864d23a11ebe1928ed9060e0c8c735831f1d7e090401147238d5a46d2120c70d0baa17241ed8e7d03a217cc01f81ef106223cc482882f1216203439187850f121e3476d8ed50dea1a14343849904e6395474f81af013e031a011c1df07b639f469f8ea90046085c1128e911da60d4430c8215003a01ac03482410f5d14d620f8529085d090675483db1cfa008c10b8e9106a2077c1128ed30c3208540328e6300d201ac010801d03a234fc1b891e106020c1c191831f064a39ac75f8ed9007e17cc29a825b1d3e07bc120882b0bbe243c2fb8843234e3b5229ac1d1048e02841168847121620bc0f740239d52077c5e1835100460dc48e38e9f0a6a08541ed8e7d0ba2187430c8ed71da617a461745359a7e01ac03491e10a69471e7548bc300460a8c8f44c2f83be0f6c73e81d1048e19141178847121620bc0f481eb060e00fc7878e6a8a6b0dc41a881df07b639f400e80650602398c18f8ebf0a6a20ac487884323e23a7c0508c2e80472f0c1a881df1a7e008c8f6801d00d601a43d7d1e10609008e7548bc300460d440ef83db1cfa07442e785d10c3247d417f8ed3238e0c1c18f85e91d3e07a475f840b10563b2c48782af1086) (ReplayFast.packedGroup 6 0x1c765838b1d220d042dd85c10c7e0f6c73e81d10c8a190474f8ed503ba0a4c13991e71cc60164106883912221fac1c6837106e6090c75f809b0022049c735833910210e361ed8e7d03a20e2c74885bb00463ad40038ecb0682191474f82931cc6016410688391222216c3208ed504e616fc176830706121fa475f438b851e0a6c8e68e9e8417082c1c58ed705360e34748438b8c1e46b2105c20b1daa0e441c58ed68723001c76580231d6a0f6c73e81d1052a0a6c1508e9f1d22398c1e9834100b2211c8d0820c8717082c76a80071d96008c75a83db1cfa07441c88911108a0f4c74f8293051e398c74880590682083441d890b11e20e2a1e9c1d106f2094c8ce439184163b540038ecb11de0e2e3b08edb0f661abc34c420b800e3b2c0118eb507b639f40e891e70bfe1d8c769838b1d7e09fc3d0820b1d3e0de41c88e9105360a6476b8e63014208d4422891111de1fc41c9c7b30d6a1a621c8c0071d96008c75a85ff0ec63b4c8f3838b1d7e09fc3d0820b1d3e0de41ed8e7d03a20d0410d820710722444422918f1ca9082e0038ecb00463ad41ed8e7d03a20a4c14782950c9a398c7488ed70d0e01641a0821b0d561bd41058edb10761ecc48588f10d310e2e0038ecb00463ad41ed8e7d03a20c241c5824f1d3e0a4c1478e631d2201641a0821b04161f040f6438b80463ad41ed8e7d0612001c765837303a207bc415890f106e210c11783d31d3e3a4414983410f5e398a1c4c20d001208d2003c3db1cfa0e2474f8757000d0e261c483db1cfa0a441518ea9042e3a42003c38907b639f40e880071216211c30b8ea9042e3a4415882af0721001e1c480231d6a0f6c73e882f11aa45941c58297053e3a4476b821b0c8a184c76991dd03a20c44387800703dd0e2e8b2882f07120f6c73e8ea9044a3b4c0118eb507b639f40e887631db20c448df81ee8713008c75a83db1cfa07441c48e91052e0a8c15882af1d523a7c76b8e63048e0e3c423890b105e1e8c1888ed923ca0f6c73e81d123710e260118eb507b639f40e883891d3e0e2c76a85ef0c86094c41183111db20e4c17183d51216211c1188003001207ac3e0820487ab0744417883b03d60004102439387b639f412985ef03a246748fc8847121e242c415883b03d60004104838d8c2246b21c5c87b1d7e0e2474f83db1cfa07441ea83710716091c754829d053e398c76b80a10c8a184c8e78234871721ec75f83d5071a0e2c1b883891d3e008c75a83db1cfa074441191f9061e0c444878e6b1db220ac1c991b890f70e2474f80231d6a0f6c73e8309049e208a1eac0231d6a0f6c73e83d510460c1c1888ed90f420f5a411c3891d3e0f6c73e87a303d220ac731890f056a474a1eac3891d3e008c75a83db1cfa074412282471d520a7414f8e631dae1914309915d106e20e448789111056234c1ea88231db217cc38781ed000f001c2e148238f420f621eac0231d6a0f6c73e830706220f543d08ed88713008c75a83db1cfa0a441558ea91dae184c8e08837121e238c41591ef1dae008c75a83db1cfa07443d1830706220c2476c8ebf0712204476a91330bde190433381eb0932010c8eb481184f21e841ea47a387b639f40e891bf03cd1b963d085ff0d190e4e1ed8e7d1a7e0e4a054c0a90b09185e14f91cd07b639f40e8829d0462028473143d3851e029c74f43938bea17bc7678ed5009a1fb48a343919dae398c1c7c64505f507a602c81d1071e08242d985bb03d2110c17d438f83a220dc41c890f122220ac42281e90b6a0bea1c3c0630ab90d8e479887c85f7028411842718b2a14ea053c3db1cfa093c0e8913107a608b2011c0a7069e008c8d342418b760832098c41f094610c2011c0a706a23a441a7824106aa0d4c1798371004645941c7839307223a7c09882711daa39541ed8e7d03a23b2c748919d109a21fc475884b119a2044422891111de211c4858891105e210c48786431a7e00ec04f83630c2e07ac8ef821b1db23b4c18d915f0dca39ac76782df084201348a785fb01d610fc24c80c284e30f6c73e81d11a7e09fc72a803b05f608b4423884b12162334417881103d6086c76986f10bee0b7c07580c309320f7434487a3232d04c6053834f1d9609041c78e9f05e60f6c73e824504a63b541ee879f08263b6a053c24107b639f41388ed5014e09a41299168814f09c476a83db1cfa04c433d8ed90be609041b8802303be074469f8e550076208c43d8ebf063e0e3c1c3839306023a7c2ed87150c86027c1198617108e2134421831b121621fc4878e6b112223ac1b1915f1d9e0dbc02681890aba44e48ab8067005a058405385330b0921ee1ed8e7d1caa00ec1388ed5026219ec76c85f304820dc40e889050f1a07bc417890b10f62f0a411c2711daa0f6c73e81310cf63b642f9824106e207441c883971d7e3a7c4828643104607ba221d181105509c61ed8e7d026219ec76c85f304820dc40e8844304e20e441cb8ebf1d3e241412791e703de20ac487884323ee08b233dc1df064a1c4c1804443826209041b8802303be0f6c73e81d10e2e0e4c1cc83011d7e3a7c1838323064a093c7358ed9007e17cc2214271826209041b8802303be0f6c73e81d11a7e09c424c87ed1d9e39542fa804305f6456c48481ad1d7e0c7c1c7838704fe0c041ee8e9f0ba2175438a87a30f3e))) (q (q (ReplayFast.packedGroup 6 0x1eda3dcc5a30f711ed62d187b4899b168426644c78b42131a265c5a1099507b60e881ec83cf07440f34877911621da462c8cf11891fee46787fa913f233c44f47ef92161fba40fc90b103d200e4858802918f244446348d392224722447c911111d20b6488882c919b244447248a791fe229a2a7c90d0a9d230648b88c09147245c4514865922e2192461c923118521be491886e90ff21fc47a48cb90fe238244bc87f112d22d646688b49037233440d4805919a2012410c8f310411f9e48787e69193243c4764815921e20522e1c8d70b85231e46985c28adf23242b748c5919615ba461c8c50add2306463856e8a9f23042a747fb9186153a008c7fb00211fce3f980108fdf1fbc0084353864a1c4c0978353060123562cd88d49e1f05bc0de47bb8b461eea448c1df11213ad60209166871f07541c7420183b208020ffc1d903fd10ee210843a8883108422047198a3e1c62099c521026507ee0ec81fa83fb07640fe41f983b207e210ac1db042914fe28d853e8a73146c29c4497884a125a21ec421087910fe210843e88ab108c22a424383ba090a73ec3db1cf90c0e0ef8302860b077c182430183be0c0217ec1df05f90bfe0ef82fe9d23077c78743f787ee3a42477c7711d691d2e3a588eea2d707748b551b582da063a8d6c17b0802070a8d5c44d09f612128d3c0db117f067c1fd81be880b101472a48bb889a1572454c2211fc111d623a855c914b14a46f443c58e420f12296c7e5231912ae2af85190b26196c21488a90a5a22fc45d88cf121a24744528795035a12aa454c593035606a43ca84ab0eaf247446788a8878b14642c983c50ead465e74b891c8f47111c25384630f46228a3c9c5fd0c791d5e3c981430ead463e3d78460a31b14342d840d581aa035c01651698b2e14042d5516583962b8a8afcae3027a324248cc1d91231456e1c6841ca2af1dd43b985de913b15dc2c187ac8ceb243444e466d8cea19b24fbc1cd039627da336c66d0bbd453e2cc87e30b592176485885c90e31dbc2d183ef0e821eda1eac3d510e1451e3b783ef076144ce45588988a6f146429644378a6e235421b86889db723dc36a4467888e119a76cc42908c11fde00888cd0fed3b5e2fb85de9dab037c8a14e97919e22fa741cedd1d06086c74b48ab924622aa48ac51b1229235628d88d491fb23fc47e4ecf8e8e18bc3b34eb58faa1cee3a287c28a77146c2ce873b0a7524563988914947b146c51e4e9f8fd6220a0a8c15702a200b2748c17b1cd7067c0e14e638b0212f21fcc3b30f25082e1fc820a9cab15dc42d408d811a021c0164869832a0d2c1c18869185f245c4384c2d8a3210a42954c2b8ed6208a433c92310cd309e3518c258e961d3c2ef4c238a1a16a2444c88b11112f0e49488af91fe22ba1d8c2e307612f061ff9138967b1f5c56ac5990b5928f60aa853a9363186431e49218b2e141c2d449198bfa07ea48ac59d0a7509c628d82709213165c28485aa920b0c5c807486b86962116486886a904f2434413483d8e8e1d0c2ef461b8c3620f45e0461b967a186c422438d871a248230dc61b184e1ca61fd83388c37186c61683e50ede168c1b6836b184630941718741076221c448b89250f6e1f3c39448f18ef61de42ef48ef8a3e1de438c453d8a3614f2475c51b0b3614ea471c51b0a7523562198536917317dc343489b8a3614da448c12b05f921f6203869f0f8d02660bc84510ab9025e04b8013013121ee2cc87a88eab18542fb87548e6b1a8c35285de8e571cac39a85de8c371f6c2d68b3d0e8a15d43df85770ae216c44d8883d1782072c0e68ad5147a05bc28784ff0376157406b861a90bf0bcc1cd485b82f606f2422c1cb15a9210e0ce80d5037520f60e28b3c87170efc1c5483b9246248241bc3c3071520be2d1874107d21eda411c5a30e820fcc3db48118e820fa430b47f1889a12123f5c91712291d5e48c87570a5d1fa645d8793121a24623d7c8b90f47245c44d4757921a22ea397c3f702f644e2394c3911855185e2d1876b0f9e0e2c3db8495922a0f5648b892487a71ca439785de872316643f085ac871b248c440438b8f9e0e263b58792867305bc89c41a3834612542c241eb808607aa176c07f048320dc487880084171df43a887c2814f076c30f91da80d71d1c8ec40078476177a002c0051d52001c2088eca80472164415400f8bee1a22002c0071d96008c75a83db1cfa07440538ed9062217cc387800f06e20de41b98e9f1d7e0a4c14782951cc63a4476b80590682184c10688371072243c488882b10b60bbc002812703de39ac1978c2e801f008c75a80a71db21c3c1ed8e7d0be60c440e88d3f04163a7c1208e9103b60a6c14c838b1dae398c0508235108e242c42e88d505da0bc419f800f0b86183430782151da601ac034875d0ab909061058e9f00463ad40538ed90e1e0f6c73e8311000e3b2c0e8834105da217c479883d1092090473182a11dae191430983888483028402c82410469082e0118eb5014e3b6438783db1cfa0c440038ecb03a20a4c14782951cc63a4476b834100b2184c17691750419029e1ed8e7d014e479410540a7800e3b2c0118eb507b639f40e8863f0b760e2c748834106723b5c14a82a107223a7c7318ed506f2016405085ff0dbe083441c8911108a08b40538245231a3afa19cc0231d6a) (ReplayFast.packedGroup 6 0x4b649608214a3c700e48f152dd8076027496dd24b03dd4b662e9821300594b5e30c8214a5ab017c02d82b8a5a728ec1f18a80a5a306a48ff4443888607ba967c619259b017c10a52cb8c8608c28dcc70f024e46e40f752c9807607ba95fc039035e4afa963c0ed00a601ea962c7c125654b0e1f583e907ca2fa2925d24b017d4b0601085dea57f45f405f52bd835202fa95dc1b7019d4aae02a92aaa573028411852b788be18a295ac64504614ace02c92aaa563017c0164bc587e22f12957c60f0c4d4ab68d08208a557184c10448418d564a6a2a6c0590c2208221a4c629119621021a3c03b03cd061e1a4854d068d04a60c38128a55300f42169179018145c62f792a722e2199a953c03b1cf54a9623c9188a5470164951516185ae458406152a38c22213e16b884f041116ce2d985bb0ccd4a8644b8806a53f027c118529d8e260c0294dc6470d094a662ce873111354a5e23d85fb0092110294ac5f70bfe1d9a391c5e30e454a4e34989110e8247d2948cf311ffa09ac84e528f809217ec23d843e9fbf193430182770d113a26182833c9ceb180430287a69ce339d4112821f045239c273ace75044e086c7444e759fbe39d2804d00904ce3cfa824d00704ce3cf275bceb7202e3d2c12e909a9d6f3adc79b825b1e253ade133826120053a467a18e911e013a2e75b822704363a2a75bd04904323ada946c18d02b94a2e945901504a23d22945c255049e3c427f9d0751e4e099c7f9527da51649f479182531e1549f612c927ca5173d3480c825120f14a26944825504ce3fda944cf2b049e3c52943c25921e14a1610d821f1ff942069429287210209547ac528784ae09b47925285a1be41c412c8f44a507011c30181fca5033d4c128907ea4ff181c0fd527d84d63fc27efc2211fbd49ee30181faa4f316542d65277809614fa93ac04b009e14e2939c56d098d49c649488af122149b644d926d11c549be471889b025649b60268158a4d715d42bb83a08927124c01652698b02070a06ac17501aa45260ba81c1037e05e48a45267984a1f1a613c7c3184e1f1217fc5c905fd49964658834a4c7067c0df5261885a223c40b525f8bd239ec92ec7c10411496e00b830082eb066c0ba81bca4b31d041a55257861a0d2a910d221085904ce0cd8132a28f201446f43d5a28e0f5443852558916132a929c67d0f55475e11b839a8e2f1c5c18051d182f24742488c4e90916111c488516d89d2122c8b691d68b5f165c2d744ab89d212aa453c0b9114d494628785b08b5f14242d7524f8eda196c3ca524d918a2472925d16f101949263318794a487490c925924920ce099c790524b848e097412d8f22a493093c1288f30a487490c7fe8f0904aa3fba921d2431e0e09847f85247848e097c12d9078a48b093c129909ca487092c1248f0a825304a40bf52418096181c100523f809a461291ec0df0241435e2c4848b231e1afc8eb447188e21572482d0d7247a241486a523d861a0c4480f50d7a076435c884523b885214da8cbd197071148e6050822ca1af0c2486b486b846e0e820b1c87107de059c171874110d6249a0aec163002e057291bc63b08fd48d6052802ca4671dac1e251c38c9a470a918c6f70b5148be27e86a10e1148b62b985a8a45710942c252298e420fe2913c61511e1489632385de87f31db41fc5223a2ee10b2910c8971069487e85885291f894876300843ea437050c8c740e3805a067407181baa4331a4c3b5883b0d4a1ee406583df0381485e22a855c914f162425388a70a5548563b688c2985705a461592138e82153c49352118c0a10ea43bc38310ee247a248c4910979483e3be87c8a41b155c242520b889a1342904c55b031d481e3028440a40b111c73f52038386039607080e5005948063ea877123fb1d143df51fb8e821eda8fcc60923091a9641d88ab0ed61a4c3da854b09991a8e35286a307a547de3238688a3eb22bc49487baa3e7168c0b387410ff624ac3da51f1898e2f0c3da457f8afe12f28f7c3ff23db1df43e151e9924e059c2a751e78ada1ed21ccc3990b094796316852a8f5f1ebc29551e1888e1322463c627118e23728efc049087947762ff868682fb1f942d8417782fa05da8edc7e50b5147663f085a8a3af10a429b84a5114f229c45e518f8b1210a48c78536a3a7131c36787ff8ffe24028e8c17500591ede3b587b6a39f196c36951cd8c0a10fa8e4c0cb0235471e24584c8a38b17a473d413382ea04ca8e0c0cb099146fe3fb85c2a373008c177519d8bf610fa8b6c6ad098d459e3f3881ca2b3013c30482009cff122c2634c299136238c0ab843e9247013421f4917921e030a488c693098d243e3f7880c921b01140248538921701842ae48ff8b2a16a247ac04b0a7905de0bb802c91e7137c32d88ed894a131c45588a0886f146c21b44f3883e13ca472c5f11851002e0ed800a8727183c1c941eb8bea07aa41bc593106d0bee0e982fa826317b409848e1843a39fa175c1d705d5235e1109158919f07548ce488b83a245b2102c1d304090bbe0eb82ee85e3075c178420983a60822106c1d30419081e0e9820684630754118422d83aa08b2119c1d5046508be0ea822e846b075411a442d883e10b2217c41f085d10c620f843083df07440f744c98b421322297c5190a5d14ae28c852a8a63146429847b78b46)) (q (ReplayFast.packedGroup 6 0x8229f6c1af16b54a469f6929104b609747a65291a7da3ce41339290a7db09a4135825f1e614f569f693d51e1209b494853d584c64f529f6d0051e2a098480c53eb8a520c6c655516780d6485a3ebc7710b321f5c3d4434d8e820d320a3d167028d4c6e28d851f0e79479e26684cb0a96479a06ec0dd263615cc2bb84d30ab206ea0e0c16f03811df63be87bea7d3005c00983010ba208529f3c0310bc6128c9f2c45d08594f8e12b88cea7c3144c0be53df8fb616b29eec5430c2d4b0e31c863311e12fde9618bf6a0c31f4c8305355895e4d5291dc55f24754b060ed92c0a1af138c86b52198f9a486290dc55f243530ae2d18c2a8f4713743d144f3806e13ca8b6c4df22d941862c79060a7b718cc3b353d98f1a3aba9ebc7130e79483e1fe920ea7ab099478553d38bfe1cf27c8c76b0f293bd677a81011f2149ce3dd854b24e54f4631785dea79f1dac3dc46378c76121a318c6370c62177a915c51d245513de06f84f7279b123426a53cb9042224a297c76d0cba14ba9e4c2c9059e186a9e3c2d300ee3aaa769ced32052086482e53c58ee21d428fac69323ea39fa99ec44526794f0e3009184a78304ac9dfc04b02c14ef62b284c6a39b14e48e688e285770fd415d53bb809607e25c3c3e707d62e1a9dcc2d902314e6608c81230196136c26452c387d64b0a179c2f327314ede10e92aaa76b077c0ee839aa76715d43e14463888e1374231514187fa45029d8c23f057d4ebe30085ff11354eb634f87bea757173c343452f876e1e521c3c58b0a5d019e0338386a7532edc5cf842917514e9e284868ea2ff45fc33353a58b9600b243ac8c510e94e8e2f481eea743071c55c539f976a0b445a5539d8b2e141c2d54887910e1b5a9cdc2f10b6e07ba9ccc3f5272f0f2c8eb5395894a4dd43c7520589ba48129c9c1c715654e4627a85aaa71f143c347538d877a2e4a580d38d09ce13bc580538d93fe138c5014b05960a2c4c2728a06a6130b2c984456d8b1e1e542b684a4a71708dc143538989be2ec29c3c5130fba16c29c2c1c7156d4e0e300843aa7031054876537f9d3e1072993c38d264d4df62c783c124913b668d0880c8d4313a476c46538d42135224bc653092d4dee1f390dea6f323e436b53778cb6197c52b52538fc6494a3a8c75108061f229bac4270e363faa9b9c4ff0d1d14be0a0852e917b122c4c242ed91ae015417644fb89f6451243bc8af1179151e24588ab1186151c73f43f990ee0fe29b8c06b04294d3e2e2934ea6df389c2518e3ca6db20ec3dd51f9809e47e29b5c985124915be2a7856ea6d339d421d536786664d9602581fea6c7012c100536182560c0a9afc5cd0bb21a229aec271239a4c329adc64d04854d660ec81dd05054c5e98b891aa33b11dc8ce535782560c8c18053558c02192c34253538c0607fa9a8c64d0d094d3e2e78684a69b016c048534b8eda1dac681499f8b92175434245a58b4a267a100c60304014d2606f811ea68f08f41d053458c0e07fa9a1c45309b10aee11b82baa683037c26a466f8cde177a99fc663017612a291fc601247d4cf63118484a67724340c7488791fa221a961c3e707c6332a5fbd2c317ee2ff299cc41d1d3e159a3f8c4f90fe14cde16882cb0c3531961d483af0756319299ad005248a41aa999cde51c661ae471d5331884614742ae51b5829e46d2997c29b052e1f22996c555031d495684b90a10a523ef25fbc3e317ed261e4928c2f0705261628c8589118125ce4c2898700591ffe4b9897100591ebe3ff86d4810b1ebc23040838106000404252158d261eec5e19254933f065490a499d933a267c01649ab935626b4016513987f644e2995c1bf265315dc2d6532787560b2c20e532589f216aa991c65b0cc62f72990c3e507c22e1a98fc17b0802070298ec69309be1b4a98dc4ff0b5548ee2c4923a97ef0f841f28bf6a2e309ac8b852a3843e4a8a927c58f249d1a963e686a4a61f193498752e1822e4b8294fc24b253d49161239244a6171dac985412980ba04a298cc04703f107ae0e881ea826300f40985241867649028ecc59923b149ce34992730f71124e26b84d508a6124a98bc8fd0dad4c56030846f08a923b624588ec91e7122c2c788f2a517067c0dd51158a3a108c3a2855ca0c30ebc92750338e661e9a3f4c50b096d14be39087e90a5d3fae2ca889a9d07109421184ff01be134a738ce711d0608841138feaa007165c2d64fe7a22642cc35991149d27160c3d54e719dba418410c903291c339c480188e11fce088c7494ff3a5163fca989c1e124fa09a494450458eee1eaa801ce711d56400c10c9044a46f10842119236a6231474211874902e61572987c2730d11463e94d86850c921efa8b6c4470b22158c214813d0a6e463c45b88ab22d9473e27691cea61b165429c530b8f9e20ba3cbc3fd23d91e4616693088acf1e442b38796a61319743694c37896246225e2cbc5186d4c1e0ef81dd07454c160e38ab0909f016442748d783a6235a011c02305e14c0e02f8090a6030e343dd52ff86da2a9297ec645045d4bee38782f0a5f3089497bc25d0c354bd601d92daa5e717f4978c04703f94bbe2508b5aa5db01fc975c80510654ba62e78688a5cf071c59352e58a522eda971c3350f514b8637e82dea5bf06bc2948b5ea5b3128c63d52c98be64b22960c23b0472) (q (ReplayFast.packedGroup 6 0x1e9a614d27f185207e2632ca59039a2d9262fc3bf18ca317a434c74102d20f9c1d4876f05c621a28dac1cf142145765b181c517bd451e029845d00fe451c3154cef80b24574676c0cf103620fa673c6470dbe1a2246dc60f0c52236c8d288d699c3075405080530fcd1c9e29485ed024e1c9c331940299bb0dc418243498442184422e80370bda4f5446b865f069114d6020853499b301740c580909963049c97d4081912e201c0404c9f8de2003a2abc5570ecd2a2e54580bd14412a0e24f8103150523964728ba4989f0cd493d49d9894614a458448e581760ffa2eac5d50d1921ce2948041024e1c3c18991b6908714a4020870f06262392046cbab011a0dac64f408d99ba276c4ec83911a260f0c0e28c0d19b2036c8d38cf50eda072c587816f06da210c0dd8cb107ae15dc0cd83b105c616b404682fd10e61d947598845219e313c110818699b30f848d38cf4998f03948a54c9f83962c3a637d17d018527064e0923a987b195ca0f4c29809e49da5f9c0db263d2f06223848b2731139622384e509992e0e245933e95df1acc3618e3494eb111c2459404878f164c1e39248938322dc4559204937f1f6c3a291ec8c2f165439b8feb26ca30a21ccc0a715de072c5c14151872e0e6206bc7450fb647ba06ac15111c5029e30b8ce70b2a146c1c88b8306da327c1de89bf138249e434781c5039a2fcc53a816f121245542a4884326761d843ad8765236a03547f5855d187a46a4016921d014e035c4708a7305b20a441eb927d18dd185e5e08cef072233b43b587cf1706164c1b68c9f077a0f143908543038a185c5f983df07ca0ce46634ccf8d221ee251ec737147915260b788430a9202325e0cb831782073453a4bc197064fdc0b78bc1198e064c59e8ced0eda1f6c2d884db1212336406e8ce1091616840b785ad24f249442bb8ce7199e06ec4c28447019622b426453f7970607145f946a38d4648029b2c5fb0ecd1c4e3039365073649ac194871323524fdaa12c60726c94ece3a293b327bd4f962f393e4a8473d8413e8f108da3196c3685421a8423f941108ed2a84307841138ed29ca700dc729516b8bee1a12054d16b0c9a02a41215105a202441435690faa317190c04f80c7231608c29d5c1df03ba0e929c8c51f06054d1e0b781baa5b71c841fc528b81ea03bc726417182e2242a035c215031601aa922c4a32551473e13585ef25b5467e12c8feea26b17149d54e7f9cba03fc7774a9d953a44d487786ad21e12a7687990f90d8243fa54dca9b248e49148334a9b9ffa40641268ff0953300b40d0934695231d140b787db0b5a15c42ba85770aba47f48cf81ba94f706340228111269929ce0b7928a94c71a4c273876b239e23dc51ac8ab107639fc2a587b4943f165c9c84a05808a05824c3c6631e99133e24a924e880b0b8c4c3887087ff0ffc51a81c5143d0ffe50f83ff14f6072c3948a0487ff0ffc1c88a9a87ff0ffc54e87cf099e0dac53143ff8fb61d141c893df153615c42ba8577080a47f43e18a1f07fe072c53d8a05099e05bc3e981bb0aba2a648c6919e899f133c531ca050396287a267ca7307c2133c54e91fb124a30bc50f8a7307c21db41d8836d14c5133e3a287db143e508445681c5146a072c9ef85b1140a15c42ba857709b605bc2ae91fd03761114267869101961334548542194e6287c1f0876d185e0ec4531836d03962812a0fc22b050d0fe63b682e307660fe2a0ec3bf08394db636a936d11ed506e1fd839ea64f4c9c438438d871a21c2a0cc7f71095505e3f5940a8f8f1dac3e687b48b6b1d143e340238b6a16fc01181eea82b17ec22052b98c864ae2a09c47708754f2e12286888ff314a429a87f90e494e6e26084f0a58b0d740345289908e45bc42e939aa1a7173c31e500da7d207fa7e9c27b065a07ea034c0a7042a01a42ae4fc98636222a7e3c217258a07b27dbc25311153ec613b92f2816b3ec405a8fc7062e0c247e44fb19f623edc80e831320153ede185831920193ec67d88fb3061a3eda7e3c0b51f8e0c447e940b586360c5418790d281670eb41e18c76816349f4944826d04ae3c1a008c31b0a5207442f8841f016607bc05880110fe6225c4108eb5017a052a058c0b1016a4f2c0a540b38a52107c415883110661f9c4108895029602cc75a4149824e0522a08c70f05dd503e2f9831b007e07b2975c03725d601faa06c015047207f2a05c7cf1f21502628785a8a80f132c07784a8a80b48ec43bc877099148561f99292a3cf20ec455869323ce06dc93945498226066c0dd41a78cb6122c2c986930ed6168c223891123e222b42a488a30fd6230425481a70f29037627f80dc920f137c90a4727824e14a43878149120e1c9aa01c14927974f2c21850d58a521c3c472500f869e0bf27e5c12702893ee686a8fcb1f720c2c8074fcb862a0c247e550d5a03e3f5418790d4a3eb137c8fa540185fa2244097818e979b2f3c5e6865b178d4bae97581eaa543179c22e8083254210b29d2c1d9274a07fa9ffc04727fb17f40ff50c38a42146c0b050bba7fa430c35b90baa7fb1af435c9118a677054c99d536586764d929fdc053006203b403f53d58bce235c216888f10714a4694893d4a7f306bc0a546518ca2090a8f3c8ab1076479a9fbc5390e794fd601c81af017d4fce19a9344a7e3089495353ef80b2) (ReplayFast.packedGroup 6 0x12943c3852a814f260c3a9893d07f2029c4ab49458e422042053d3111c1e05bc00d802b004e00841c880a71332263c4ca87ff273a251c8a8817d261625fc4bd857709b624a42458447037622bc8e040a79c1e0e444ad93110b420eb40c9894b039a25142458591014e1f949f09279128225241ff936b2615029e21089e7014e2044985871b124a3fac4c289e2928b251448493e113a9252e4f593e1039a252a4adc76f0eda27ba4abc96127c2254c0e68930927b0f941f089b70e8a383c64a895687f3260c3a985a1127a20dc4a9895f032614642c689ab126224241c8895b12c6122c3b683f8935707344a9493d927a1d4a4d3c2d1083924f6707839113364c4400d802b004e008449e89c513861ffc1d7859314a626ec48481cd1281266e3e887d313dd24f61c8899b127a26541ea836d137124f64cd8871125a222449287eb075e418449e897f121224dc16a841c927b21c449287eb20c20ebc4968889039a0f5420e82d1133a0db449e499d921226ca4cdc3911c1e27bc4cc83af039a252c48489db136a41844aac2d126fd05561c887531306255468d89a90056006c0108027262226741f085a113561f4c3b68155134e14642c589670326073449c89091346122c1fcd24d20c10556210930d1fd6259c0aa871b0326164c1fc899a9a374f8449c81cd12cd27861f289dc934b073c49b49478a1a48da4a2c945273a251a4c1c9831349277e0b3921310e127763b786930f7126960e389a5039626f61c88994936f32644e249a5803600ac01380210396259c4cc8c990ffe4c2c49281cf0fd624dc9f08909131e41844bf498392ba071c0e5896690fb1d143ec887c92bb1f6c64748378842006c015930d1fd61cdc0ac47538ea625740e589828f6f15841df83868ea7260c4d2816f26621d4c3a489bc8ea705bc99884210f6e27747f5875324f11ede68d89e107d205bc1c889df0f9e4cc439f87b7124a1fac41b872106da26da41bcd1b13c220dc4c14d1b9a36383e0b791149a37260c4d2c1c5134932663a48c9582f64cc2646c7990d0932265508c1f019a346a641c5771d2519be33c866e990317fc2ef4c7f8b3216a263ed17d1036030c00080ce98f71f6c3b348f3888e10a44794c7784de4bc2231c4470852122c2319133099123660e9861311b10bfe17f81fe98e31a4c51a4c67a34e2d5a5efc1cd16a92f6e39887a897af1a4c76d4b63839a2c9a59ec44724352b9e37b904495cb0e442d34ae189b6476256dc5130d1d2afe2038a4f81b607022d3c5a716c6242464493e1192a02cc22b88a7038a072c5ef8ae501ba2a446468c990d26244452788af252624a463887b90ede1cbc63b4a4f949e0f9463b4a578e6e09c252ac83b11561a4c2739272949f0f7c4df8c9907d60fa45ef872f18e1169e52b81cd16c502ce52785a7016629540e681c90e522c9a52ad169114e29540e28b5b1422455492885870b3214b45b18b610fb60dac32d8b6516aa1dac41189250fd6502c1b68c6694ab1ca45148a550a5a2f7252ad1550b3215cc8b4925117b2295476a8bda94ab2f7c59383c30b22229c52987db17c1294e26f865b0ed6502c3498a35122512a63b5858f0cb613b4245869314c628d408288a109512946169861a8937493492740b3949e45a42d380b314aa1aac24d8a51167a1a2c5088b5b16ae0f645b182d50cb60ebc16f909c94a3126c5ab8a5122d21aac1c8868b093602cc4538a1116ca0f645b182d509da196c1d78a6321e213e45ae4a51893645a45ad449b816645a40e68a51149a16440c983ad0722293452886ab114e0f6452b868b26ee493c3b68e0f1c163d3448e88c50916126c52984f921e129562d38a4f01662afc0e6852d14a92afe9248a4e81672afc92491550b320f648b48577038a02cc99f852d15b52afe8aa859907b215dc287916924a21aac55f81c501661f6c56dc36b15b62b7e0b78add81b606ea56dc68b17be2f649918bf70812437a55fc6ab0d16229c5ad8b5716c60ebc927876d0fb60dac4898b6524fa2d5441d8823164d293e5ac839119020f0c2c985a7038a07345eb8a4f02de2a4448493e101ba320c63d8c7f18fa196c26f940b2432244a2d3c5a715ba072c5ac49f781ce22fa2d3d1650b4e2aa455f859922aa27da55fd16915be2aa42c88ae50786196c93b933f15ce502c489883b26162b6c0e28abf01ba05ec57084df24314cfe3ed9250a4ef27dc55445a78b4e45548dac1cb2369169e8b281cb25ce1aac8b485990d162d6c93b85a7039e284493ecb630cb603745ae84df234e2d5c1ec83af21e149de92891b4a2cb4594924c52d16c145962969164a44f13fc2d851ef839e2aa28b3c59727bd31866309166810b157c21484dd088e021232ac5750ca9457601b93e499271d142da92270f85229e45387cb192648ac1c8915d0fa647ba915c745275a485e2ba93dea3df2d840e28bdc8807100c9d94c93914e1f2c647c4072765319e1df83c316a531960c581710a5a485a3d1c4290f452486026843c914f229c3e787d112420e4464a839127c2073452b4921914e1f3c1c88b62914f0e443e58c6519321f4c64b8921191632646418b6524f2324c2af842903962b9c1b685b118ce4f8426d84fd0e4229644538c8e98cb1f2c9288c650f961f3c3e88391231a32520c4c1890ab947b6013802b034a48aa8dbd27b24fe))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc402882b234a15f42bd8b0113ca35a463d8dd5276e36bc30c8065042a0d5c1a887511b960e94522850f1aa2040452383e5148129166e2810b148931ee1118035148620cc40289e51ad20acc6d78055021601fa580c4571b8a042c6e2840f148a375430a862b185a07841434a45806a088c521882d10a220ac8d28c2d048a4edc6d786190c56374c35982d68c5717dc377863c881f00d41118a43106a232c2b88dcf0b5231ec11186cd08be18aa0f5cd33081e07aa351c51b08ae11746e684b12705103e01a86ab1932374c2f7840f1ba2089c521883511961a8c37486ff1baa373c30792b68d47103c6e88c991ba617bc35585710b521bac9578dd4881f15c437d86fd0b5107ae69981eb081e3a0c01a857d0aaa290c4158833234a20143518d690376014c07a8b01144d290e61682451cf617cc2f48dd70ec63742351c2a1053237549558dae881f376420786a301fe3542351c57b0a3a15c449d8a430fa61f445228a470d4647f44d687a5170718545c1440f985a15f42bd85790aa2154c2aa82191b5e0a64997829b052e35a46ea84d91b96070c3d98c890d5e374c13f840f1b9107ae2b885ad1aa203ac6998cb1022a143c2848d6900a602747418035185a091428d8e0f106639ec0f585e108763732707d17d100a02fc0e5807a996315c42d54c2d9962383c6168d331d07089c63d4c2d996230b42b88e831ca60b7a741c571022e16aa707cc2d1c1e0b7c6588c2d0ae2394e37f85aa9c1f32c46168d510c3609ac70786f51ba5383e6a88e0f04d6374c484868a9c1f32c43c28ae51aa209ac1338dd30f3e3722642c52909463212502c51b0a420cbc5024d1b86e226a2658c5710b5926fe22e89be993315c437a923089e30cc42784c95875e0f0c5ab4c2d9b8a30b412e8d50985b3714616861a98f71d946e84c2d844a085c1118dd11b5e34cc96783570822372a5c1c51f0a3a17dc9124b058a52375a4f2c05301ee01fa278c7a113c90e76216839d09e12c060e3807a95071304959883f10360342531c2491e99097e12f8a631e42095c7984a6384da0964833425f9e7241ac12a909c848f091c12e826504963fda123c25f1e2a091c795425f849a097c78349ef84ba09946d3489ba312509444d49eb80ee2d2a4f3c4a31c3d27962ff931a93c7128471149e18abe30b24edc45b1505275e22b921c93ab08148c988ce93a7165c2cc929a93a310ec9089364939b13f40be49cb88ba10ba4e4c7cd14c5004601f8010938f00ec8e749c580724fe24e1c03925a126fe01b93d4937b00dc95049bb862643524cec447133925ae021896a937300c496345d38492174a498c58f1261258e2c9896290e717c443940858b1202124dbc25d27e110c62fa8430936b093495c49af84ee470a4d6c74518f526a61898cb0934b01b472949a38fb64eca29ac5f10a69268674180a6892f011c9f940ab8156125a2a3c5a10a8d26762af90d693371f4c984499996022c124c1c58b245125de2cc92528863010c21844e58f6a2f0c27246698c86027c4468895112e46044748813046619a41dc80c692d717d491081ea92cf012c19981f892b300ec25080f30185252e90f90cc929325244a59001043e40a24a5c21b042e42ca4a4d05d208608947f247f98be21fe20dec5850aaa06f2372c64d0dc924e60ee8015004e02948a4493189c22e0a3a9c0cf102a20222edc1a92361174e3228377045d14e637a84218dee16c219dc89b067614e2053c931014e176c4d087530bae174c68d83fd0d5226bc4b38d1b127226a43e8869312921f844d683c30b26294c21089a2929326a42eb85cb0722242434289a5225924e60e68938927b0f0c40845db8bb64c440e289488bb724f405385db038a25da2edc5db07fb0ff44df45db838a176a4a2c6930fa21eea2edc9bd13324c2c49287eb0ed61f3c3c287530bae174c2e581c90bb624dc24c858f26fa4f84342896b131e1aa416c869314a6196c20a90c49287162c1df89449263256449880a7128607344bb494392621ca40e6894a9263029c4a187291262072c49b44a98f9a12a24acc0a70ea625644c1839127c2469c3d889cd13a225dc4cd858f133926ce47b931c933b0f0c52949838f624f841c88909193227544eb89bb1336260c1f4892d111225fc1e189a7133925664ac89b31212276a4d9c0a7234e459c4e44959814e1d4c4d98e0f234e25649f087db106e27349288977139645b44e349b3814e469c4e949ab8ab64b124d2c9a30cb626b24c1c9db261626ea4bdc691057525ce34987410f69119e31284668f2f1d143cb49638786502a4b0c83b2615108621084250a12165c25b495f8a2616c24adc5291fa1255e3e889e089371db42d0848b0935252e4d289529293071c4a94947892a502a2d2d30d24823faa058d3130161055634988f2814f029c0aa85a5072207144ca45a5814e05544c185a5038a254a2d2c0a702aa1694988893d803600ac0138021038a1ffa2d2c0a702aa1d4c2d281c9038a176e4bf8909126d16963b681950b42122c0e4858f0bb614644c285a5124a244c0e2930b20c224f42d8898f0a2624da49ec7db0fca27aa2edc1c9075e1e141b885d70bb624f44a387db0fca1e0c4a4859523d925262c789e514a6278a4a3c01b0056009c0109279038a25ca49ec7cb0fa649e44f188b7a7c20ffa1fcc8a1116e) (ReplayFast.packedGroup 6 0xcb469c415fa30208b20adc861028b45f42ed413b9b66370419b8d94808715c42138579097a146c6a18c851a5900fe01f8d97028a04ec021832d27fd010e01f8d970276011c0a280431b8a15e428f851b0a4215c46e8815b1b9a354424b8dd7140a0cb46be93530a52374c25e84a3189632ac10f83131b5e371c1a8830082b7146c01f8d97230e04ec23c91f9028a15e42b884bb05020cb48ac413b828a010c6e2803f1b2e34cc196813b0302057c6e8815b04520a046a88dd3020209ec8d48dcc84f7128c4de415f807e365c0a2832d1a66010c6e285790a3615c42fe876327fa375c48c91a926ce004c6a882811b9a12f46be8dd3094614a46258cab043a0c4c6d78dc706a24b5a09dc03f1b2e05141968d33008637142bc851b0ae2057c2fe876327fa375c48c91a926ce00bc6a882450502373425e8d7d0202374c251852913b23ad465588970276204c064415f807e365c0a2832d1a66010c6e28dd104523544080815b048a0a046e985e30d86057c6e6845d27ce128c44a88e911be16cc314415f807e365c2bc851b0a4215c48fc9187009e12ec0af85030a0a35f45038a6502820ffa0adcdd1007e365c0a2832d1a6615448ac8dcd0906117413d84f126c6375c0ad8d7c84f737346a880431b8a15e42b88dd3097a099496c415b9a6600fc6cb8145065a45646e6845d00863714114851b0a5231220a2c0431b8a10546e440c7893247e2032c457230d010e01f8d9700ca09ec2be857b0a3e1484021832106060c04041c34f0741010e01f8d9700ca09f46e9827b1b9235440218d330af615e428d85711b8e020c19983351afa375c3d681af0f1a21cc6e691f9230e03fc25d85051445020e01f8d9700ca09ec6e48dc7010615ec2be83a304fa374c6a885790ae246a46e684bd094632842b88579235212f41d68b6c810700fc6cb830b061a35f4a128dd680cb00fc6cb89031bae019401f89671b2d019601f8d970afa15ec28d8d7d22e6373429480651ba217f448c8fd31aa20c846e48dc7074606bc4398b8f076e2d7a032cd7d007e365c8b98dcd0a52010c2aa818f0aa2010c31184831a66373422e851b03062c0a021c03f1b2e011c2be857b0a3615c49f98dd7008635f403292f1263245cc301832d064237346e987ad1b92371c1d185290f1a21cc67e83b50b4d019601f8d97008635f402393f31bae15ec2bc851b0ae209ec13e8d511b92374c3d6878d035e2edc2948dcd23f2461c23c84ba8087011c28d8521066606340af403f807e35f40ad8064807f30b40f087511bae2c042be8555010606ec3a88dd70af614842a980c71b5e0a5c9978dcb007e19ec1d28bf6807f372c14d8dd50ea2375c01f80431ba217a461682450afa15ec19f83511b8e0e94093830f03de20ac42c88c905d60bbc1b985bf1b920e4c1988dd90f360f5a063c0831ad200fc0218dd10436184402c925d1485020e1e78dcd03c230b43a88dd70afa15ec6a881a90106031c2518dd309e237241418315167e0a741928dcb074a371c1b98b42818f00fc0f08c2d00ca1d446eb8c7b0106290c419917d106220846a881a90ae20f3c1228579081e115c06480c7020a00346e28097168e060425e827f1b920c540a240838086020c6e8440f879e373461680431ba209144b58083844a086c0418dc4879f078461680650ea2375c63d803f008637442f482450a3e146c2908049240e181423c91851b9e126420781ef060e0c3c18a931b1b8e37241e78302881f019402480431ba220cc8be840f03b636bc10d8c6f1275103e2078c9898f70444580c28309e20a1a3a8c0650ae21d4458081130b552c1602493c2960335a43a880eb185a091401f80431ba217a418d81ef106645f46a8809d25791d466168245007e010c6e885e9063607bc419917d1056469403287511b9a01245808b051b5e086c3088c89127631ec64cc065185a091428e852100b600b46a8809b018532260218dd10c22086c6378c7ba7de35a2637c0650092016c0498479081e373a582c0650092017c04984791b9e103c28e852100ca01240ed805f005a026c6168245008637442f481ef106645f40618d5096030194024851b0932477c9e184791ba6373c2508d508ea330b4122803f008637442f4831b03de20cc44a8831104201942948eb50a6a115c3a84a45863e0a0a3a8c51b16020ffa021c065185a091428d92971b9a010c2fa8751148a35f43b18dd70a520ffc18d81ef106622548c18eb50a6a115c580c0970302053405c8d50948b1d44032851b252e37342fa8043185a0914290818d008a057c04b830708ae11f40f78dcf10662254216849f1aa11d46032851b252e37342fa8043185a09140f080eb1aa2056c6be87511b920a0c18a8111022e07bc6b48dcf1066027424f8c6e8ea30784616806502b635f428d92971b9a17d402187511b9e045c23e81130d4618ac6e28d6909e2186430a8dd71b5e375418d8fc68ea301940ad8d7d1aa2146c94b8dcd035215e42b884db093e12dc3a88ba506622c120adc51b0a420634022815a8ea3019428d92971b9a1d8c9f58dd68d47045c143440f820e35420f5c457012d020e14c8dae80cb34cc0f58dc5081e01946e88083185a07843518286810734cc0f58dc5006a088c5218833100a45f461682451aa2040403f80830012072c05f40659b8a103c01a82231486)) (q (ReplayFast.packedGroup 6 0x38da1dbc31f00450d1e0f0802304560b04522405780460c7c1db81e1066e008c0f4824b04560b04183857d0af60a0c45383cf0886211c8b78347042e13c41b883a1056236cc02b8d7a89e3147c29083690609110e2be824b16c2008c04f822b0af6147c28d8521081e0f7c1d0822d060a0dd46c1836722bd103e011824b013e147c290822d06e20c141d6834f1c010f3e36e86e71c810ede01d824b013e0c1c2f781ef10564604965433780460c7c19b43b5807600e46bc43938a3615441da43818bd217946d543378046077c0f4824b013e15e428f851d0ae20cdc6c481090702191c5c18d8b0d9a0e4c24c84b70c02177c306861d1af6087c16b916110a6000495643938046077c0f4833707022e0c6c4824b0456146c2a88393093e361c1dad3c32706012424243939b12077c5c18d8b0d9a0b0417788a7190e1b6c6c943819b12360c2b8824b04560b042bc82891b1a12ec25081ad16b50cde0f4824b013e08ac16085790ae200e419b82890976229c1c081af1c0a383470b81090c86128436380c3190e204c37091af1c12178c33343818ae215e419b84bb04560b04144824b16b60e0470284a11c190e06125857104560b0419b82890af212ec5ad8023060e0e041908392874b127c4f143938072092c04f851b0726042424f84a127ea369c7118e33101a4a5c8b78d430446079a1c9c51b1c5638b46d189c70946040470f92971a7d0e06183824b0ae208ac1608337051215e425d8b5b004615ec19083250f5a169c1c08e2d0f1a38ba1c0c0390496027c08484a127ea369c406916f27450cde01181df03d2092c04f830717060cdc71583210072368c0a293a2866f008c0ef81e9170608ac1608337035e3824190828325f2367219bc10903be2e0c01c824b013e0c1c05f880d22de0cdc70493a30642367219bc09f0072042412580bf101a45bc183840b066e229c1c086cd16c21b6c9d183211b590e060ef8b83060e386c1908da503ce085c1588dba866f08ac16082ef86420a0a011c1e90046092c04f822b0582147c28e8d8105de37b40d783371be604249fa917d10aa0e043238393050607cc0ec85df170618746fa8db10d9a087c16b4393914e25a46fe8b830db637d43668b60870337cc2bc85711bee0a241bfc4bb25dd0cde0118d8103d20bbc6f6840b1bde06bc01c824b013e04149fa880d1012460419b8df7136a0dfa19bd17722de360411583070dba0cdc1c08505093212c46f88eb51bf60e4c6fa85e703de0cd46cd43938c2a18aa1c0c22b05820e046fa8b8303b20a0c9af4381a34245bc18383812746366a1c0c6470a3e14740ec86030bbe18746d8821f0a9a0dfe15a8d6a866f191c160851f0a3a2844499828303e62e0c2ef8a0f1bea187410f8db085df00e4125809f028a0a02157c6dd253507a60f484150046092c04f830700720abc1908325063e38446ce8e13256a17cc22142af8496027c6fc8ded256a211c8b78281860e0cb41988d9b036237ea0f4c0230496027c1838d811b1e4ad41908325108e35e46c8916f259106c62f981ee82bf0c846bc40578496027c116884b059e4afa011c4150496027c183802306f2015c01d815f1b0636141988d910be607bc4159181256a363c1588d7b042e07a415a8d6282bf015c01d824b013e0754183812702be4ad4423884b22de21740f381ef044a085c2db85b90be60bbc3fb833f00a20a0419881b0850336cc96b8e08836338dc96b8dc082bf015c0d8803b0496027c18382810076092c04f8225042e36ec3b1815f1b8106c602b803b00460de4125809f060e06c4700833102be38720d8c057056206c2140c145068d06c601d824b013e0c1c70883311c86057e2f981ef028b0514419415b8c26081a02bc24b013e056c02b815f0c8a4ad4423884b22fa092c04f822b03aa0b04183851b065a0cd46c18e130072049c0d88e0323f245cc24c8289018612c40848e0483631c3c42e841f0be21fdc8b1860d0015057e0118379065a38041588e1081a71704118405782b6008c1bc837f07020dc41838d9d1af20cc46d5870f1b3e0d5c09380391a4e080c125809f0a2e0ac41578da91aca191495a80f1108e212c426885d22fa206c43f82ef23fe06c40af8409036a033c069805100ae130c96b88c51b4a21b435c860f069a1a620afc09f049636a495a884d10fe212c40d884710ba03c4322857b0aa61ec43df815f0d320714306800b019d057e35c87651b49056e011824b013e056c6ca8d9d1af20cc401c8dab0502057c6d44281824e00e41bc8d9f0496027c14080390496027c0ea92cb253e369c2e085bb066e20e41c98da50bee1b6430a82b51aca01649f787e7043a223431e8d2f08ae11ec29a8da08727087c2a682b51ac90cde01c824b013e202c2ed42eb843e36920adc02306f20dc41968d8306d20cb46d980390496027c0ad815f85024ad20adce0103b208ac160851f0a3a38440ad81f30512191c5c185df1c12183410f8735013e102415a81b51ada03c4677415b9c223804125857d0aaa229c70b87bd08120ad40dd402382b6092c04f830702be00e40938023045a3674423833110ba26a46d5402380464a24119415f8496027c1838d831af20cc401d8d910be607bc0af882a82b7056c1968d8282b7092c04f803902b6049c01c824b013e0c1c17885bf04660a060a2884a84f7) (ReplayFast.packedGroup 6 0x4e6c6d1434386860d1428b851b07da0dec1be83ef183630542928527098613142b743cf80860edc1a3815f004600fc2dc83cf06d215f42bd85530aaa0a9415187c91b3e070c2d3823717ed0f3e01c8307044a0cc41e7883322fa47fc1528d728b7306a41a343b780860d1c0af8023007e0c1c02b83b70b8a18642df81af0b6e00e42bd85530b720a8c3e485bd0aaa0a942be82a30386147c29082251ae6386c8ff85a7101a4b048b7804903de17d471045bf9b3a089470445b98b720d5c2dec40b1b3d16e611283570816386a2dbc5b7044a088c6a045b79a5e08a46d243b78086015c2be834702be008c01f82c10af6154c2aa82a505461f240e18369042a017c28582750b4e06bc1db8d9c84eb147c290823704ea3a222d3cb5516ca0fcc593450b9b3e088c69d43b7844634e213ac1dd0a3e147411d8c810519010e1a38023007e07742bc851b0ae20edc282850b008616dc11c940d22e6181c25e832d1c1a384c70182651909010e2858023007e0edc28283350b4e34e46a18d4704ea09948b980431a79169e2858335004600fc1db8505068e08a419680391c1a384c7048321054a16cc6f68d6d1c06075c093809d00a6107c29487e7111a04c2285c023007e0edc1a3815f0a160cd40d782610a0a077428f851d0b4e177ca0685b71a8e08ec22145b78a3a148402392b08b4f15c42bd83a70f5a06bc2bc851b0c1207cc25e8b5f0b4e2d6c9b785290f1a388a285c50504520cd40d782610072142c71b8321054a16cc6fd8d771c4e075c093809d00a647fc20f890e8a1715c42bd83a70f5a04040d7850b054a16cc0d7851b064216dc6fb8df10f1a4b922dbc10100da06bc01c82c10a36075c09385b70a5204641ff45b784c2388c6b8878d013a014c8ff8993121d16ce2bc851b0ae247e48c384770975142e160851b1c6a38cc19086b30f1a37d44398bbb14463884382850b23f114160ee851f0a3a193430185de876f0d1c0af8023007e146c3068619076e08a471a8321066a0cb46fa8e371c12075c3878261035e13c413b917316be14a471044f19c1238dc2bd85710f5a38cc35986410f1a17ac332899311a10ede30c834702be008c01f857b0ae20edc6a28d4104f60e9c13081af06420cd469b8d4703ae1c3c22182771a861eb43c689930e45110e28d917316be14a469e43b78b8a008c01f81dd0a3a14842214347804600fc0ee83070a3a14841a383b70b8a18646c582291a5a110e023805f03fa08e401643b7860e008c01f834702be07742bd851f0a3a15c41db8d2d0452362c19a832d0bfa36446c185df04c219346c687ad0f1a08ec2d343b783ba15f42bd85790a3a14842a985550ae2011c02f802d054a0a8c11f8239281a1f240e18d8522e6180c6c68145097a09946398bd907e2322a1a3c1dd0a3e147428d83b51af2097411282231b1634b41528619252e358c6c3809d01e217d40f7883322fa030c0a281e98c9a3b5a0afc023007e057c0f48d79068e085c2214347804600fc0af83b503d235e412e83b71ac60c1c0f3882b106620548be834708870a9c6bd41e9804600fc15681e885d7085c175440f8ec20cf21dbc023055a00fa0f4c41503d10bbe10f854c83d3057c1da8023007e146c0f4824505de074c1db8d651b3a0c7c6cd809d01e2016413c81271b4e103c10e821f1a5e369494b8da1083e128c48b440f813a103c40489c2881f01640e991a50fce16f49f743b7848a0c1c10b81e7105620cc40a885922fa0d1c6b6831f066235ac6bb812728220d041558d6e868f0274078805923fe0c960e280ce85df07a4122815f076a008c01f832504f20c7c19882a71b2a37046d88d671b7a02740788fc9105620cc40a885922fa20144d480c312b212642518db91b6e0bbc0248d310556014c6da83e3019d0bbe28d919d087a36ec22b8479044a279469841e982be0ed4011803f03d20bbc192c2a71b650bbe183831f06620a9c6e08db11b2a049c12e85f303de20ac42c941113520f841558db483d3057c1da8023007e07742bc851b0ae207a410b821d043e36746d28d2f06622e0c94b8dab13de0bbc6d341e98c9e07740f4832525ee3672192c5790a3e147428d857106624bdc6d58da50c2a2e0c2ef89ef1b4e17ec177c4bd190a36820f4c3070c2207a418f833105de4be46b242ef870218449f78839105a26dc6cd8dab024e0bbc1558d9e83d336746b6825d03ce1f049f7415f804600fc155815e80cb01fc0328e0282bf0cb419a8321004600fc0ee864f03d20c1c15682a7064a057c2058db482bf09842058d6f1c36057c19bc21f1db21532192cded1c26360c7048e011ada36cc09382ef8682087c2a69175282107a628f851d0c2a17f42ef415f9c0236148f18d6e828b36342518d8680af09741308d9c80470cdc01181e9049608ac02b815f028a0c7c16083211b3a0a0c0d788a716c21b9c6d6414580460c7c11582c105de008c02b815f03d2092c04f851f0a420c845288d9d27ea102c4048d9f23020d3c15a83051aca0dc491c4057804607a4125809f060e00ec02b8347076e05146c1832514a236442f981ef105620cc8c0917d017e103c1ba822c828b00ec0ef824b013e0c1c2bd8571064a05145c187ad0b4e2944221880d22de3edc0f785f31c79110e9fa80c30cb638320a2c325049600ec04f8307028a0f3e9d181ef0be6))) (q (q (ReplayFast.packedGroup 6 0x177c2ff8dab0a5231546288c5709821ecc6d186f31b59031e2aa82a50afa0a8c0e18d9f1aca19342e28211018e13046d1813d028a141c3434145879a2fda09ec64d0aa61a34372879f0ecd04c63268da903ba15f42bd85790a3e147428d85510aa6155430085df0c420a9426c8d6504220a8c3e48d9f0386031c2608da3096246143468015079a4d6a063cc3b18a60fcc5e4400f82be002c007832d004600fc098861b04ee105428d8e0d1c22382457786410c1e178c31388dd119a010c33380c71c0504c62a88553048a098409891731b06384470486030a0a380c01c86b903fa188402382a51a7235b40809146826309841328e0c80cb363471e85291c45003e196800f0b66002c0af8065027a04c40a281af169a06b4711851b169614a419a8e3c835b128c3598e248263057c005800f00ca04c409ec5710af216cc25e8e0d1c22380c35984a3189901962b8800f0af216cc25e800b00ca38346c18e03094606a45a3406580ca15c400785b3001615ec0988145074a06bc09e813b8a362d2c25184291c5a11f45a241318ae2003c2bc85b3097a002c0d68b4680cb15c400785790b6612f4005815f00ca04c46968d3d1a8606bc2518b4682631aac2b8800f0b66002c2bd8101026205141d281af027604f67118e1f0df21eac714878b169d04ee2d983a50a36128c7168b4b141e10a42888b44826309842b8800f0af216cc25e800b02be2d1c0d78d8f1b1a04c46c385ed008504c608091af10ae0b5a032ce0d1a72360c7088e0304ca040401885ed0946010c47388e922ee200c8be813101860324004813d00f5003e2fe800b004600fc0ee85790a3e14742b8864d04ee3ec400786310dde186c8b981fd04c212dc00a868d26b60f3469c8e031c0a116c24f8c46801f003c011803f135e0cb42bd857125c5003e011803f1fbe12644d785050c323ec4005815f0a361e7c3cc800f1b6634e46c18e111c26040401893b700aa20e441f888f100a3ad4032400f804600fc13b800b04c2186a005c15f004600fc2a88553001604ec10e827b0502003c28282770c42229c97981ef1a9234b40d787610886351a007c28104f604ec10e8217004600fc28d83b51af20bac69792971b420d0c6ce831f066209e46cd8dab114e003c2948dad05a61bb4648434382760bac10b82c78eca0b1620b8dac850309ec09d821d042e057c16085790a3615c41408d7905d636a46978da7252e12f46d085ed0946010c47391771d6a36ac198828d27da3672140c281074e09ec09d821f043a074c0af8023007e0c8419a82c51b1638d46fa8e37035e184c38784f0858b15c42bd83a70f5a15e42d984bd058e34b46a18d47035e0b12163c5710af216cc25e857b074e1eb402392f3058e36346fb8e3d1c4606bc43987890eca3902163c1d3058e363c6c38d811b22184c320841f0bda010c38788d0858f077428e8521007206bc1628e431c4e17b402188e9047245f401691ff00b635da162c1d30f1a17ac4c98ba9094638946f886130d66190438791b2850304ec10f81d302be0cb46c18e0d1c22382419083350c82184c2d98ded1c26380c38785eb0a52107c2e18895026109ee130826504f627bc1968e0c84f70b1413082450276087410b8023007e146c0f783b51af20bac6978057063e0cc46cd8dab252e003e2fb864d0af2146c2b88da1001e26ec294878507fe1a343f4868683df4a0c13d413b801607bc09d8261065a36ca09dc1ef001615e428d8571050204ec8fc91870b6612ec6dd8479045234c209dc00b050236f40f781e11af600e40af8dbf1b6e17b4251804311ce23a48bb917d1d6a04ec0d7810501910a060f7800b1af6057c011803f0a3615442a9864d04ee180c2829173114e07f43108db71b8600543768243135e0f343cc8db325be37020f7c00b1af600e40af8dbf004600fc183857b0a3615c46ca825d044a088c6dd8d31252e36dc2fa81ef106a46bc0218dbd0c9a17dc1408499093e36e4377916b0d121d943b182790f510a061838d951af600e42fa81ef1066225475a87631b81010e35986410946199a005c15f004600fc183851b068e00e402183b7058e0a9430c81e913de0a04111800b259e4a5c19f834511160d0c4198d751c4a45f404e80f10946030a1a2c3071c460c7c19885f51bee46e471e43438a364a5c18385ef11161acc3208833106a45f48d786670946270c6b8400b860e34ac6a1809d01e20c7c198888b138e34dc6a3882b0e1e205442c800b06490a0630c81e913de0a9401c83070a3636a46b2834311d220cc4308da70d6619041a28da1252e0c7c19882811b56049c4d4941107c20a8c2854345801e17b433341e983ba147c28e81e8868703c404e803903ba147c28e917d112a0d0c6d0800f1d6a030c6d589ef0bfe19342ef400f8932127c2518da31b4e1bbc3268279001d0d0e40d917d01e202740ee851f0a3a146c94b85fb1a5e177c029864d01a227bc26080c31b461264a0942c7876e010c1a3815f004600fc18385b7079e09744f782c5058e0a946d48da51aca0c7c1988d9b1b560e04093870f068650444308863116a1ff41bd8da10c020d121a1c70f0aa215e426c8d651a4e36a402f857d0af6154c2aa833f042a0a8c2e287c91b3e070c1a189a910c2218c45a87fd068a36841bdc5290e490d1628d804908824f0c22b84790932) (ReplayFast.packedGroup 6 0x96c12e8f508a4f41248504525a03a401c1308f188a3b41a479b82552135145e125826120ed142e211842509a2029a283ca9b0a0e142c12482631fed142e80282571fdd141e54d924704d24cd217ac2f52395141632887aa89e316244f044cf8b3a1dcc39687a8898b1314804825b04c23c6a262cf53203e097485144c38b4222f212fc11d055a1c1a126c25f049a130c1258a628987093483c82611e5509361318265049a3c8a17cc2f906c912fe00c802902c10ede0729148848f091c1db44bb8b3a14fa1dbc3b7097609ac8cf44bb9e12094c79044a18582043c07b8ef4892b165c2d544438ef21c443e4441791ee1b4a207c39b0e2e0e82205c04b26c217240ff43eda6523c3a17bc2f70e310ee643883b9099d0f4621f853c879f1dac985849526f90f360b7818e876f091c802906b04a23ce21dacfeb124609c21d8c65b0fa6159a194c32926890e962f6803d0859090603d824125550e061b6816086ff17a41138e7a86fb094412a8d9c86f7171497442ed844200c4176435986b215721bcc4ff26810d1e1528118868b3aec74e83791d650d0e3bc877b0e6a499a196cec71d921e1c7614207840e3a3218fc48b10ea0ec2175d3af0d090b5e00b8092858f07245094207840e4142162c7d307310a0602593fc84f307145fd427590de2202103c2271fc107a68259095042e087c10e901121ba4ffc75d41e79672057e0e48a2282b70ea49c6414587860ebc5b4413b8a424e4205cc0b90c3605140598ae5114e056c508890927c22d6c5b0865b09d24cdc31286d7018e23dc09d883b07d247ea0adc0b9028a02cc22b88a7038a056c3948a9102be293452c83d506da29220afc0b90c3602cc22b88a715ca0f0c0e2815b15221ca448493e1149e0f7c0af89a7192e31d41b683d518c5057e4538881110620ec3f5930b18f2322c9278c9682b702e430d814501662b944538a2912124f845ec8bdd0cb613a499b86250dae031c47b8bd510760ff49858be0828b07240598457028a2a445b14145839202e40a2872916c505165728c9527922b9445381cd16ca04f61f4915b23f504ee5ab83fd16c902e605c836b17bd04c690c8bd6818f196c98b906081732b943c288a70172031c48493e10d160dac5e9839918d60db439480dd0cb6163c1ee8c6918be31b45aa8e0b0326126a063c36b149502e61b581c516a9015e32d8b5a808713fc91e402387f6480a007c3a513ce38b2005c0430046057c00582c1001e1d94999400f8eca2bba005c3070016003c1da80570262079c4168851020a0b5a011c0b90016015c01180c7007d02e6021800f004600fc09d80b9081d04ee09d84151c0104ee0af85530af61f2409d80430016003c02b8023007e147c290813d067e0514182840e828b08dc30d413d8c360da42be8555054a30fc0e18237178904ee09d815f0aa2154c310813d081636ca09ec13b060e002c00783b500ae04c40f3882b234a057c09e815b040e184471a413d8016015c0078023007e0b0419f82750c3504ee3b280428173147c2908395069e0c12021c0430836105470b4043860e002c00783b500ae04c40f38835119646bc0af8023007e186c13c83d1027a051402186bb0d8a38ea021c15f00ae04c4183800b001e0ed40f38835235e008c01f861b04f2232c1e8813d028a15ec2a987bf105a214441981dd0582146c0f4870709b6010c6c68281093209ec71182d7020202e409d8d428503186c44a81dd0476147c28e82811c7a3ad471185fb27a10a0628f851d0589010e28f851d0bde010c14086670cd618fc3c38e43058b17e49e842818a361264251827b1c49010e2f7851b0c82010c8b8866509321e1c13d83311c4d09ee2fd9412828b146c7228e410bde1acc32080430cce38a424c84a10bf6504c718413d8af6154c3df82c10e0604f471c8e450bd246f209ec2c103d21b14999413180ae003c005815f004600fc160857b0aa636a40988da50d7204f43df8dad114e051413c83d10e0607a662c87cf18b50516007813d058a367209ec00f02be36a40988da50d7235e402b800b004600fc160813d028a0a346ce81af169a1bcc33f8da307262d1c24f8da0828b36a435c860f0a3609e46d385e30c8246ec46e88cb119a215c021866705ae368424c84a10202368c697847923bd04f602b800b0c3504c60078d7903520b0400780570262057c6d48da70d6604f41da800b028a2d320d6c7cf177905166d486410d6605146d688a707a20cc46d58787169d05163af86f91b56368c2f58109094245fc064413d9b4e35e42bc8571051a367445381af1b5a2d8437c837f1b4504c600780570016008c01f80c7058e3672063c2790c35015e00783b50016057c011803f048a09744f780571af236a4063813d0262368209ec1e90c32365428d92971a5e04049db8055107220fc25f880500fe115ca0a831f002a0cc46cd935b1a3636aa098c5f70c9a36a428d81310d0e1e7c3d08dad1b561aec2948c54826315c437686ef0b51031e011803f001e27bc326815f04ba35e402b82450016077428f851d0aa2154c09885df018e1882098c25d001e008c01f815f001609144f78057026236846d48da50d7235e428d85ff1b5614a462a8677189602f45a540c7826236846d48da50d7219340ee857b0af2147c28e851b0aa2154c15282a309b235943e48d9f018e)) (q (ReplayFast.packedGroup 6 0x1b6c2558279039a1d5a20bc4e70d26295420b4757838a1ca451c46db895609e436d81cd06da1ca41b581c50e6b28b44a18a2a8db712ac13c82b1039a07143948a3a895709e425581cb0e5e19da2f7c1cd141512ae25582790d3d12ae13c84ab0a63072c36d44ab84f212ac0e68531039627ea298c7d30786072c1f4930b125a22244d389f4895709e415881cd0396282a244c19f07f621aa18fc1c5147509e61588531091212ac1b5831f17ee17bc13c83ad038a30745e78bf50fa20e361c689a68bdf0714610431f9212163428c80dd06da17bc2d187351a0232f46888d190732064c1f2876f063d1cd61de87d10e5a064c3b7873519c6336c3ca89568e6b1dbc0c9887107aa249465784c319691cb63e88cf91886332434982d107d21d04980841c8bdf0db40b780dd1212344c68e8c5d1a4a330426f80db037615dc8aa8d090c4a2cf2255c4890a620ac41b58735038a12ac5fb85670bde1cb2255c76b078624242c680dd0eae064c1f2856706da19041cc8cb3095632b23abc75707320db44a18ca28eaf0374484875712860fa41b686408e6b0dac0e2873503260f0c484858d0f36303460f8bf720c21f4c48f88890f3f269c5e8479b921203740b7879b0f9616b42bb8adc8f3714643bd839906da0f8496d8cbe8ef70234927849b123e3394629888907c2269a39ac3c31212340c67a8bfd06da1f4c32d8ca7188a1c84168933907be293a244c5310e6a072c0e2866b09122c7c57e8ad103261e6a244c909038a072c2c6876b0f3e064c2448acf161603745f98b13073212ae2618925261512260c987cf0ed624240e281cb0b46163428c877b1592294c92784ab1596244c56388c309123b523bdc58d01ba2fcc391c7cf0ef60f943e78aeb261624b444487228f3f2bec3bc8ac48f371dbc06e8b151212255c5868795898624923bdca5307722bb23bcc7cf01ba2bdc4848a5315e91d5e3e78be901ba33144848a5319851cd629882b10b1a14640e581c50cd62bfc5918b2115a6064c3e987348ea3142425c473581ba2c5c484849b01191c1e200885a8a630ac4383836b0a621c1c48481c5234e2fd46108c1d18160fa43a087d10e6a2f3c1b68be50cce050c4d38881110620ec31689450f7648ec609869109f6300a39ac0cb01be241c60945318e0e14c48d381c50bde0e644a1872d86da2f8a2f7c76b0f9e0f0c48481c50b1a17bc32d8a530956502c489883b26162fbc5f58725a44e1c5e0478765235517be3e78bed178e4c2c1f485ee8c831dac3e786410cb6294ca058c9d12c2244a320cca91862326c2f789728acf1f3c1e1858d0e424f74919453187861c1c48481c50b1a469c60f8c0d0fa6196c5e882d10c820db45f381430e42159c48e891b1d2e23f491d85310dae30142138623011e143c2434641983e136c27484df0b5630143208c148e0f07140e5858d0e0e1cbc5688ad3159e24241e187cf0ed62b242558a53158e2b2c32093248e0f07140e58707234e2b42383c9090b1a0f0c38b91a70e0d1c8e4d38ad68e0f2b3c561870715911c5e8d38ad28e2317dc4d84707a616196c4a346f9888e137445591c68dcf220c20e466599064c1a158c2b10b771f6491542b18cca0ac40e6864f0fb61d141b692170f7e1a443738909244e49440e28be318123044600814313810ac60e682b088e311c463042b18cca07141c883fd0e8a1f6c1b692170f7e4ecc32783bd07ae0aac15a82b1053e1a9c2dd87d314722f9460989090286302c928899d180516ee85190591f3e41fc16582d100b2028467780cf0b76205c8c882308ddb1a9c05387348c9f1f6c32746e7838a28da372c8f123f90ef61de81448dc315dc0dd46c5822e12e2332c6650d891b6e0e68a068d8b072c4ae8677839a19da34fc1cb0d3307345044689875a0f0c53f4677838a27ca332c95d0cca072c3ed85af038a2b22335c3ad07862bf2333c3bd07862f92332c6650cd6480434881cb038a476428784ff158e199c56589c102862b02335c1cb038a2b443e98ace8ccb0e4433246678b3248043ea87710e6626b43aa87a48ccb0ff42c68519038a072c5628ad1159e064c1d6849b0fb6489c565464f880e0fb2320c5731da918c60739269228518ae1c88bb68c5313e42d841a789be069a30ec745252a463a30dc6b7213509d61f083a905c6107413a83828c1f0db465b460d8a9204622fac3bd078632e22f9c4d9014d17962ac8e6a87e30fc40ca876f0be9178e0f18f0a8b87170c3ed83911a1a343c2f28cd707d24c2c4968889174a0e4468683c30b861f2c3f28d0b134e312a2e1c5c30be62c222e1c5e3180e16b42bb816f0376036c2e145f98d3e101c3e245f5876610122f9c1cb174917be168915a8bcb170c5f985e48bd71a4c8f38eda8bcb301c2f1c1c51749176e8ad87b88b870ffc0e68ba48b8324c43ab937c8b6f0cec2db45bf8b7e170480b826d1e251706134826b1e9516fe7b3903104ce43da2dec28d05064ebc9a8433ba3120cea1f9c76b0e8205a41f98823124a249c3f588450f1e495c3ca456ba3e215ac8f945b98d261dac2c7865b091628d44508913272916de93a889b268a238a2d9c5b312ea0f0c4e745b3875e0eb44c845a7915239da0adc3bf02b505160a28b75075a32922b7cefb1fa209647dd453f9ea6440c12c907e87a70f4c3d345278aee0e8a292c5250a4e) (q (ReplayFast.packedGroup 6 0x1ca41b580e30732299455083d514f9038e1b683910e5207340e5808d0d1216549ef816b06d605bc99d868f09b649e43e5813104f21dac0c38a6b14b6064c53785b920c229c448984f901ce20ec8e681bb0f72053c2c086912686038a0c9c1930ed6164c0e281cd0932287c8b48a7114da1a4c4ab9219088e2494494882911ee244c61788af1336258c1c48385070613340508313259606cc63e884a830f0e442ca93df0e5205ac1b692790f960dac344813104f24c2c4968889134e29041ea8a3e826329a453c8a8103261db413a82d1148d02360b7836b121216549c785b726764d749ef89a124f21f2c1b6868f0722469c06d8adf149e0ef41eb889103220f7c04683990262061c65e83d51a01061e9c7890924f21f2c347930b0cee24b438d8889076a10742e682c10c1904c64f48d251a06316c65f854926960b8c13a8eb30446402a046ca4f07be2b7c0c8836d271e16540b7933b12124d741b591a711220e441de813526e649e43e593df0d1e0234098858d0a8904c60b7938f26e6242434784db24f21f2c2c986410262196c2dc89631226247c41d88892616269c61d4131830e30e466a8ccd05a2189409841878ed64c2c202892d0e8e3102046c3df06da0f5c26d808d0b22066c4f68cf118ba3304682854905a20b8c0c3419b811a066c6658cd3187e0b4431280c68337023432d83df03361dec8308deb123e0b8c44489a71869066e1ef8c4519e60b444d38625110d05e605181cb039a0714070839107fe24242e18179182e30643e9865b0336306c4b1891310764c2c1b58bf08337305c48485c30722306432d87db24a216c4913921717fe136c60791fd088e122c34891d30c4a2f2a0bcc0a3039a0ffc0e581c501c2193c1c8869906d60db406e816f1212170c8d38adf149e15dc0c8857d0336403c2d6875b0aba11140bc860f073233ec1ea8d2082f30f7c1eb85f50d3216440bc82c50e8247d467b83b91a2905e668b8ceb1976348c67f869f093503861c8831d0b2a49e434793df0f96136c07089f3159e2b4456993a709fe2b242dc8aca81c303842ca92790e0e0da40cd876124d903861c880e124f21f2c2ca93df02f22c841cc8afb140e2c7c98583d50eda24249c7892515d22c2c3f5833b078e2b8c16c852e82f316549ef817913fa27ec50583ad13e905e61c8866b24f21f2c2ca93df12124e3c0bc8b2315e62c3c57f906107c2247c44489a715b105e648480dd0cd605e448480dd0b261c8c3bc41798ace2bc2070c72f0b2a4f7c41b8391234e0fec89c88bf125e28244fd8a0b02ea05e40708593127a035438d926c863b0e4458c8acd16360ffc26483c30b2603744848b110b86196c5298b1d01ae1f6c9ef8af90aea064c24d91fd0e6a38fa0c3c41d1102220c4338865030e0c7410182191d161d9475c43d191d60f423a3c889134d0eb61f487d107591d0e3f2927888071f6c20141a789fe143c28481a68e6f304c60185431815069e5f58bef034e2fb234cc6991a3e1f4469147358fb61d1494a89d28e5b08dc15c46db89ba47820b5c16b153d1a7e1718dea8ca713f4073922d0ca51a663e787d31a4117961fd80e70bca134a33bc5931279035639b80d48047067c1fd93ab004517be0a7815301c90ef6335836d077916361f4833f0ace0db439683d5071a30ca2b3cb15161a150c58345459992338c66d8cd107ca49c44ee42c587320b146748a5319bd150e1f492928a63146c9d7919a89932c643e98b1a858b0b1467444aba2b223d2231d1990d0d0eb61d6838c864b1b842d5431f8abe137423142b180ee00120a1c32f0799028e0518143064a0ac418f81c5229e0dac9f081cd0e6a28e218fc36d06490ac615880a302864f840e6831e878b1d1c3a1866e864b050c05181cb27c219da0a1c0a3229e0c940b780a305624e749f087e50b6216b48c684db09fa0dac2bb8f0f03760f7c065836d039a0f145468a67150a2a540a18a74878b16341e2856714be298452e8a5b088e122c9858bc309910f165348a8f150e2a5c39089e1088e122c43b43258146453c05182b1064a072c25593e1078a45442008e54878b4e741e281cd139a27ec504854314064c2c3b581930f2912ae9f085ee864b1cbc0e580a3064a14b49f086990b464f8428c81cd139a27ec4ff8a0326161d042af8447124e153c0b29138878b073450043258396028c9f082b10bdd028e1c880a284f30fa41f28a6a814709e405186db01460ac42558279078a0c9429881cd07ca159c1b68a648a63073455043c5814609e42984325839a29f2051c0a3095609e4158869f039a05ae5518a7f0d1205ac1b58a7682d70f943e8887107aa24b444489a70649028e0e680a306d6028c1e284ab04f205ac1f285670fa60f0c1b68a5b071a28fa071d30b12ae24fc4a080e314e114be1f281930ed60f0c61787eb070a30f44b1432586da28fa0b5c7d3078629ac1f4930b125a22244d38a4081470f1425582790146150c1f2856703960da44fc40a38ed6168c3e983c30b1a14642a1819307ca072c4fd88710e820ee449289291256280461787eb118222bc50f9169070a258c29780a3140626644ff92cb0d26111c2af884b0ff6133440d816b0649150e0e589fc878b073413c82b109562a040e58a0b0eda1f4c1b68a6913060f1448985450a86219c89b836b14f11b6e0e68a9e8957) (ReplayFast.packedGroup 6 0x27ec0e38a2c9183196c49287eb099922f606d93b882431f8409044cb83922892090c4cb011a1f943e58bbb0fb62efc45e812102bf1ca459c412189960db404687db177e0fac3f28bbb09961f2c1ee815f12122ea41b58b850e820b640218bb1242a048448348bd811a0e9c1eb8b9307ca0d9c5c2838d169d057e046815e89971f8404688b50fca1f2c3ed81c71672132c04681cf234e288a265c08d17762efc0e38b39074e2e4c3b783e5011a073c51180dd12122ec45d4869312ae137c2458a3512522204457841d1222132c1608121973e032c09048b58fc22aea454c0df09fe21aa44ac89515710d661ad83589137071c59d4895811a22460e38b368f4716243d1488f888e222e2d1874123d24c2a443c1cf144921fe0e78a2290ef163c40848758b1e170a439c1c71471042607e81091c9121be0818eee90db0234255486b89aa15cc2d5427990d63be40818fa8806b00d4113845f25da09e2435c0f901da3d8a433c8671e4e03e4776486781da040c7c2485d8f7a21722e7c5c50b9d0d7e04685f486bb0d741af406b80be0dac10a85c51d9e0db498d806a8b9f173c346406b80be01aa431cf8304a23de242dc85b1c9d0bde01b82f6821b218c083810c90cb41cc7dd852920f9218e7a480ff1d7d21768778ebf08ba438a42dce9d04a239da42bcf1d1e96393c4df8f4690ab41dc128901690a7011c0ff485180c211fa17ec01705f909766ce8ddd04ba355a3bdc77b1bb920de77d8f470a523d42064c0c91d4a3cc4081909886fb00fc1be8d569063405c7a5825120ed20a6808907104a23d12111c2231ffa3a94113909a818b017c062875786d608521c4c7570711200e83a92871e911ff686d81031e891fee0468a208ebb01744854475808e4d120b8c75d19b211d40b8477f80aa1dfa3d4d1771d6903d63d48ef101ea393a086c10d1c9d1f0e3a291fd053e1f0a2bfc5750afd1fe60468ab88fd302345a647c5a4020a7c47747c19d3a3b0c12c8e4e8f7b1ef4872845f1d791ef622c845b1d811ebe3d790f684a739dc76182531d391ea607780ff1cbd189e30885e90c4e499495342078f52081a3ddc26b1e891ece05d89868f5f405c12990768f531ea410d82211ced1ea680b8ec1043241423d2d0f1202a09ac7a447a180b2506417d438987123cc21edca230f9e2892064c0c907b51e7e0e38b388f3747440e14795a2ee14d2064c10f02023d22062c0472605000e06280030191018e074806323291e4e55087cf153d1dfe018807e8ef7002c6ab4779a3f211dc47f43db9c9e04241ed47578eae393c0788e5e8eaf03dc0808ef082e3024c0b8809680c7018c07447479c26380c2948d828c9f18643274223844639dc1149016844708941118ec08a2b115c28a443f88ae10fa39bc4570c791c9e1b492d68e47014c07c80d08e0f09ac7a9467780b619da370c45701251b6e01a924b04f11a8e2f6924483fb09140fe469f8dba47da1afc35f0ab91a66301827d25e11a2604e80f30ccd19de08980928cd718543c9466788b2127c2f392a88ccb02ec5d34075941e2a9c03a8b448c9f1d74034464183922cda307c4fd01d10cbe387832e8c1b036c203932a8beb4c845ca83e916f10b7e12282de8be7073c55e45e5839e286a1bfc16f06fd17565988b2f08522cd22dcc4291711164e5d5842917411646940901e8b1b09447a9456b944a159e05d8baa8a930dac5be45458392286a297c1c913e1142e1f28a2e899b163c7c844c987d60f8c67a44ab894a28340e78aa4894b07240e389f080af015c5b08ba70cc62eea02bc05715ca197c5d440578cba015a249c0b7017a2a32246c93926b5118e21183fe884b4ebc23144238ed6061a205d27f095607e21e3c245078d10162e485d487df3c2c1888f4087ab406c7a7825120f50f1e9489243275e45ea1e1c6631edd04862878120877b138c1d6c5630e820eb21dcc4df0b710eb634984470ad50e9639783d687133a940768f8a870f0104393438587d225121c1d1df12420f321bfc6e10b590d0e27a848d0bc90cee03a807715b106ce2c781b2865f01043fc419b8ede066a193c50b09250c763bb866482b7056c0a242f78bce272a171c55513550b16193840a84f300d41bf427589460e920e6c77f05ed072e13e8c4e838b17a44db41b38f9e294a0d3c22111b5066e1f78404832701b4a1041878ac20e1a0bccfcf03523d2a011d1d1004505ae197833104e1054e34987af1221053e24586da8263108c21285f281470d0c613408d8146073404687e527c2038693c83fe811b07140e681cb014603840bc808d038a07340988a37029e0dac516414f8b2a4f7c51d839114720db433392790f960fa4985892d1112269c5134131872207141b6808d0cce1a3c93c87cb0b2a4f7c4849373271e0dac098839917c630446008c1d183e30241f4930b0cee0f544928929125a1c6c5fc87eb115e22241388feb12c610740a9921d23124c8c1608bc1046e1a8a098c36b271e4dcc4848391038a0db4046866724f21f2c3478131029e1cdc5fa414f834e24241f4930b124a24b43f5888912c6269c5e64131a71e4dcc4848391038a0db4333868f09b649e43e5859527be30346108c15180a164432d848b0262220c47c879f08221b5c3128bd08263196c45187eb094a038e9ba83b0811b072c04692790f9616549ef836d039a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131e3ed81c7098e023407187cb074e22d455e83eb0ed6242455981b30f6a2ad4297c91309fe20ec48d44c781c602342524379811a14ba0f3c729121d038e3f080e282bf45a45b5415383922ce2071c36d07ae010c03683a703ce023c3ed8909011a1f2c0718bbf1752057c5a78b9f07d60b442748625083a054c4428bb10cea4dcc5db93a90abe11a2071c909011a469c1c58379164a2cbc0718b30871702345d58b511742038e32d82d109d21894071937886f324243b583eb067213fc9b985ab0ae6161c1c587b5122620ec1bc87b8871702345b68b470b860b44390841d1d3e0e2a19cc76b011a0ce40d987b512aa2d2219cc08d17462d1c34982d10bb5079e1b683d7074e079c3ed808d03021f2c2b2815f067228944878a1b118223a20afc08d02bd0ce616a808d11b62cec5d58339098e0f7c37348db8302236c16a808d027a237a49cc08d030224e43948b3a9273239c46dc8db11d2131c49248e7811a2cc40d98b328acb02343e581c91446289450d83eb0f6a247c44484cb0839131e27680e283cf1f6c1b683d7011a010c3e583a706d61ca40f384c7121e02344738b3a898f165c2d584db22d2287c04681c91122284c5128a1d088e1dac1f586930f72249449487eb115e131c2b2838b0e361c841ff818d04e124c65be838d171524be2ca8a3c925702344be4923811a2cd248ec08d1659245e0468a16921f023450648f1811a2cba448c08d14310de634883788d4b1a9447b47838b46277a278c4f1251639fa278c10b01f6041472444ab8f061fb2212c51b08490ede0ba83b687630ec43fd434385aa196c2768e2d04fe3782090cb31249e2cb2021c043121204820a1c693156904863ed808d068628942f987db011a0d0c51281210f0a050c1eb81cf0e522af21a1c121008602343e583a70ed60d0c44884ab117a287c27886930f7224b444488e7134e283a473c08d05aa0724464c13d165522f604683eb07d22caa255c891011a0dac2554891868604843c2814307ae010c3e583a7074a1ca43f8c76b011a0eb447389f105aa04f21d2c78507490d0e09087851192050e3ed8343011a28940a185f383922cea0a1c08d144a050c2f943438f961f9409087db00860d0c2a5c36d10d913c60468a1d03922cca265c08d05a20b5450743438ed6132c04683a7028613c41e583690686152c9858929075a23f44f88aa90f222ad22a5c76b011a28545aa865d0a962dfa278c1430ed6132c04683a706d217d41d68aad155e0e3455343ad8b2e02340e79169143e16ac50a8a19143a136c1d644cb811a1fec32087fb011a050c1d8c1cf1571010e3ed81210f0a02343f287cb074e132c27883d707ba1fc48d3889116762eac0e38abd06d62e1c16c80431766137c071888311e1038e3f580e30761224604688bd121e2acc1b58890921f02340e38b30917b02343da81b3122620ec98588bd122e2dfa45ec7b5122620ec0d9876b011a22f41b58aa5156a0fac06f82d912f61ee245ec1b3121d1fc60468bbd16e62e9c3b591a7166e071c55c836b0732250c411813d176a24a41609373271e22bc5d78bc1173913c604684f1117a1fc459d81c706da2af23f8c08d074e1dac48e8b3107d6071c559836716fa1fc4411491d8ed602341d387b50366244c41d930b06d22cac5bf83eb09fe246e06f8ccf10d5245e16c8042921f0b6404681c700862cca45ec4f1011a22f45d58bf3234e02341d38b95118b17d4830891f111223c245ec3a709e215140468bf311232df498583e90fe324b444489a7168d151606e808d0f6a06cc489883b26162fcc5bf44f1811a13c41b68ab889e30234448808d177a2e9c3c283a717e60e6498589250fd6133445e805689971f6c090808d0f9613c43f888c5121e15142658b3a8a8b02341d3854513e2286c3da891310764c2c1b38a148a8b02341d3836912221ed42a24911811a244c41d930b03922caa487c08d074e050c55e8ab30f6a244c41d930b11eb0da455648c58fb6023444387f109e21f6c090808d0f961dac1b488cd0796073c5088a1b142a23149be48cd811a073c50b8a1b142a4184462c7eb11a11fc6278808d0fca1fec4628ab902861902278c7db02421e143e583a707ae233427887f111b623d43f588dd076123d60cf808d110624944748abd1e1e0f7c478c9a716a123a6046930b0e5e239e3948aac91b702345d58a1b0e5e0b5409e8b7c8fe30e9c3e581210fb61e141eb88cd09e215b446d83b10fd61fc246dc3a70f9604843ed878507ae2334278856d11ba1fc6468872f0fe12346492808d2616221a3f8c08d039e28522b6c08d0bc913c604688d111b6239c32d83b1123a246c74b88fd0ada2cec5948a0d166a06cc16a84ed0e422ccc36b84f10c461fc459743b1811a1ed41d88b770e422ee2473c08d0a932eac5598b6d0b86250c2a448db91a2023446d88dd124a15b459d8aa50ed620bc46fc36b165515b62b6886c91bb02343f580e30f6a13b4512456d8cb6163c046836b0392284c51283f31429038e32d87eb01c615b246dc08d0a8b151459848d1811a060425548cd82421e14464c3d7011a1f943fd81c9166e23143948ab8918b1f940e787fa8a170fac285456d91461fac2b647918d26139c3c847b58cb613322a5c69309ce1e4447b88f9115620ec3f587b52816152c9de48c3918607240e78ac29187) (ReplayFast.packedGroup 6 0x1dc55840e3811a038a19cc7cd0f69054e694800b1a69038e1c880e2827b05047eb40e38086054c0b583a701c62efc1bc8bbd027a0ce4928838a86730db40718abd11360de40a980e3177e04f45de83a70749038e021815302d60e9c071895f244e49e4928834306d622f41c183ad027a0f641e5833916e611845da43ad97522eec5c28b3917622e7c3e8921487070db4071434382a6010c2d6857715bd038e1d3804302d6054c07183b106f216c427f834307862aea1a1c3430f3d0de69f081528687071c1d640e38086054c1d3925127c249e41a180e30e5e0da41eb40e381ba038c5d88b9f17762e141a5c7d10a85038e06e813d078615140718bb48687010c0a9927901ba4f84928816b074e2ea45598ba3172e2e9c2e185310ed60ef42b28b7d0e5e0d0a0a9c39102a509fe2af87a283cf02ec72d415382a6118c0a983db079e14ac0f38abd177e17cc2c780430b62136c27e8bb309160f720f3c1530f9e054c33083da82a70f3c29583a703ce054c51189f1144a1fec3da891310764c2c261415383ce0f3c295834b02a62af45de82d50be62efc5de865b02d6010c2d885ad09f216545d08bb9070610a488890b104fe1a2a0a9c34b03ce0f3c295804302a617941bc83a70c821ed41b5891086f30de455245e5808617941d38ab90f6a244c41d88e9261623d41eb41539576054c2f2c0e706fd0d2e1e7834b157a17942f9434b8d2a010c29583cf03ce0d2c0b583a703920eb234ac1b5008614ac1e781e7069605ac1d383c30b5a16541b683d712721cbc5b98593976a250c1cc43c3956a06cc55c434b97762aec5d8834b07da0dfc1ef80cb120e1d041b58b8483cf0f3c1e189f1144a079c4e68a1c83cf288c02185b10a1a22440f3890f01c2111c28c855f1856130e1b58a1483cf06d41b681e707ad0f0e4e6852b0cc2163c1e783c3157a2ecc270848b0be60f760b580430b620dfc2d6850d019616545d0836d23c22ee45bb88ad0b26157c39091e4878714ac33083cf00860e9c1e1852d07ba07245978b2908c249e459a44618b1e130a1eec1c925fd0f0e33083cf008649e41e183d70e5e1ca45558ab712862ab21e5cb6b1736250c5bd43c3808649e429583cf0cc20e9c2d883c30a1a136c3b5858f0d560f2c1b68369155e17d44a8894d156a2ac455b8aad10e2122c223855f08521d044088927125a47c438f871d0cea222434b869508c201b446343c380860f741b683c3155119861e78abb02a617961b6872907ad0f3e1e781cf07b5118e09e8bbf0fa22eea1e1c0bb05920f0c37b8f3e878702ec1e143cf910e010c1d383cf039e49e450984631445176e10d8e9a8b1706040398074879f14ac0b583cf039e288c48b858b0ff60da4466458b808649e41ff85610a3246344e6889106d2287450a84470f0515b63b5876f17250f3e1e58369039e46d451183cf142914ae1c8816b008614ac93c85c28a5705ac29585498a622ea2295c16b0a562ea4291856d02d615222b6c3a702d614ac5d485659756108c5b645318f9e2eaa295c16b0a5614be1b68ab28a5705ac2f244c7888e23b2261c4290abe1c848cb852a87b3170c5b6894316f90ec69c98b30875b239c59b434b83920b9a198c08d17610ba60468bba85cf023459c41ad8f261f443e98aa2830b0cc44d6416b8b2e010c2d6413d8fa606b2071c5610a322ebc5ce8bbd111e0e62043c58b10e9018602e806122a5010e3f2804280db0b3c20e4043810e038c09e8043234e02341d84043827a038c04687db177a1f845dd8087157226244c6804300da0e9c5c8816b01ba24245d78ba70b1e2fcc1cc81672616204449289270e361fac413940b0cc219641738bb504e24e3c09a8b9d0ac60612173c3e50e82059c9858927108a0d2c17482e7104e24943b585190ac2130c445818503321124225813f237d05ae071808d010e0ec209ec0e3011a2254043c0e3011a021c3f08bba810f05ac3c2808d01c624bc1eb80870e522cda043c0e3011a05ac497878507ae0f743ed8bbd00861f2c1d381210b2a24343c2808d131e262c09e81c905821a3c510850f1212021c2db81a10a624e2a0b5c0e3011a1f6c5de8bb506da2dcc4a1812186d60e62071c7e10fb605ac26380e30f960e9c1d6812107ae469c0468b3b16522a942118b3512121a3c27f88e6875b02343e58bbf167203744848bb117520eb48d38b92875b137c349808d07ca1dbc51a8881134e2d3a090c7cb074e04841d2d1a7121202341a18bab172a2fcc4624343921215141b4808d17160f944988b468243023426387cb074e2cec09083cb164e0b2c1b4808d11910486263808d16761dac3e583a7165a0f9448488e70a5e04820b5c16b0fb61f841d387cb01c60f5c1a183a50e5e21b21d2c08d10fe02344368887011a073c5098a15084623441ff87f111ba15b21a1c08d098e038c3e583a715762a944f88abd05aa04f41d28aac82d71f843ed816b068602341d383ad07960da443f808d110e02340e783ff142a28442c588d10cba505a1d6c343011a21fc3e58343011a221c1b4876b075a23321a1c16b011a038c55e8abb074e2adc2c5834307960da45548aad0cba251c985434381c6023455e8abb00862abc1ec809701c602344f884c7154a0e9c2b28aad0e9205ec8b48ab303662ad427c834311751596046930b124a1fac8b490611565)) (q (ReplayFast.packedGroup 6 0x1b45a6477da0963aec86c90dd0692437a3bcc2631ecd14169ad850483db02345074023a5da07b200dc01b00450bfe00d82fe800f006c00343b380360eca295c01b0a550ede00d83b68e8b006c3cd46e580361b922f7c01b0bdd0f1600d83c481ab006c06a43d380360f4a39ec01b10791cae00d92028147006c051466f803619ba336c01b0cd91c1e00d8c928df3006c9614177803605da0d0c01b03411b9e00d91568dc7006c39546d180363092367c01b2299177e00d85de805b006c01646a987ce41fc79782671ff519f69c48ba88ccb1994818824f210d199613482571fe90c7618e87a48c2f43bc1368f5e863b0c74134826d1e21177685e909b04da3cda2ecc0b1052a4a422ebc08d1661172e89d83f7253916362ff93d68a0f377c4528d7e897f3dc47ae85291e05105e7fc82671e590f9e1f3824f0b190f9e80f82551e350f8e1f1901f1e3609b481c43e387c61c1c88143e384d2099c7b7431da056099c7b0428988ba0bb205bca8b016e19920efc04310f5056633e80b2804b06440cd401980321f6c01286a8814f1bdc0584025a4f2029a00cc28b0512082c046801912ca00940e3894e804b02344b286a900860b0401287e123b20dac0ac89710fa221a44c589750dee0c720acc6a9008607640ef87e11f72241439884be804b02344b28991077e1f3c3b5836b12e2456c41140198d52023402181d90052006401281df003e0f8c3ff836b02b202d43b0808d00860764014801903be0dac0ac8fb90f9e0e444c843e3811a0f8c02182c10bb207740ec85cd014e1a3c93c86ff0f96262c1f3898109f2287c1da8c8d01610f9e046893303ba076420b865701610f8e06e8981014e4e3c56d93a724f225e44c5892b0f964a4a053c04303b200a400c81df02c2029c05a428985120a2e0468996851307740ef804307be0e6c04683e512e9082e021820a850b0efc43b420b83ba07649ac9243016504c614285070165029e2ee85cd07221cf2015c08d16e5009e00d81dd246900861338ff48037268400d8021011a254a010c1cf011a24da00dc289072202344ca83bf0036009c01080a700560c1c2eb85cb0086287c4e6897f0416263c342865b213a4e9409880b0851302341b6896e849b093411fc2890165082e49b82d5131d02c614580b1016502e63b887d517b502ce04680b915524b9c059823f04162d541f08c6684172fcc11f40b981722d9405983e907d60f945aa8b270e5e2d5a05cc0b30da22c9c1f383e316aa2d5c3ed820a816702e45ae8ae50f0a010c11f88a70166143c289850916b22d84345805716b61b8c5b287db0e8a440c1d783bf16ae2d4c3be86170d221b3a371cae501ce1a4c36740b3847e242405c8b5d01662b943c2823f114e1be43718b610dce1a4c3ed8b648df308fc9f080b315ca1e145b0868b00ae446c886829f266e42d2367c8f30d9d02e637c80b915511be611f80dd25cd1b9e2d7868b00ae447a371d3e1047d02ce11f86e30dce2d740598a1f09d22d6a373c23f01664f842718b608dc74f845b046d1957e08fe50880b923dd008e11f80228d9f02345af46618582198433446c7811a0ba41df8b728d5302344b6435b86b60d541cd46a19dc2086483143a996e60ea45c846978d5a1ac488c4695811a2c92340d0bb219644a436691208ce3137485990bd0d6242fa26ec4dd0d821adc86244dd89ba42d2334cfe70d7a1b1c89246618d721b3488d464183263b4c8d18e7c8c5308847824627a1523f0429490c082630a5414981308be7137c263869311ee1b3a2c0c08d155913660778e6488a7235451943b387661564229914a876722c426c85810f350bfe3388681107a4f6a0c3c76d0766061a17ec2fd05fd17963c58ee48b170ccc47145898b92174431e45659dd23b442948e6e8a8b12c414645438b920c0229bc71526ad14c600e83008a5f336448580908a574ed454c44678c8e1aa2003c28d051207cc00342d7803a0b5a17ac04305e910ae2158536838701dc2334099a662039466381c30afa026226ec6ad216d131e26f8c70894b1f343c8449b8436189a1c6c7d107190e1e1898386830b13740c244638ef24622230c08d170d0f76046932087b7010c42f43d9808625da19ec04306790f5e02187d6871b0f941c641ef83de49ea063c7d3018d0ee612c866881cf1f341dc40e581ce029c07243cfa4864d6c94843c3832206fa1d8c08d16750eb62bb8e62874f02345df43a581ce28721c5c2c3169905ae7e190ab0a52431a071c58f0935010e04683910086038c0b5879707ad0e0e0e48b2884f7073c55a416b872205aa0c2c4290b12131a0b5c383008649e41d292510716038c0c286230b6213fc9ef857523fa1a441d6874502d6274430e827b07620db498293850cb610a41d343b186da4e821d6cbb717762e7c5d8855f088e481489986a0874b09ec1b684a48717038c02193df030a16c42ba86e323f909ee1c8804324f20e0c071874527be06142d885750f7e1a44371827b24a213fc1c58b3516722cdc59788f3166509ee021816b01c616c40c2874527be15d43df86e30c3a1a4493c827b0b0e0e0c1c58b39166e283432d83a50baa0e9e3e99110874b196c2d884db0c4618a45998b2509160b4c36888f711f222ac45194068717010c64780e28707038c0b5895d1662071c29743798df222821a1c58b00ea) (ReplayFast.packedGroup 6 0x2e8a1dac52d076a0f2e27e85b0876b02343b9878884ff4e74021808d01763d4c79f83c107564ea413f8c7f0b322b9a00dc1dd0035070e27181c2850f1abc34b40b98b3a02e2123c247050d0de6921828286ab0d5429b431f80861e9a13dc08d0795021e296810901c21f94046939d00861384043827b059202ec7b28f3f1ea61bdc3eb83ab23f23d749d483b504fd09ee043852d02121f949ce804305b609ec1bc831f21610de629687e5011a4e7456a93a8863f010c9c040878a5a02349ce87e501c204240ef85c105b60c7c04382cf16890c7e021827b011a428c85883af04fe1ca40e485d484ff16e45c7427ba70647e4146408781c24e74043808d059e2d2c07bc4e1085209fc08080f706f2129a0efc52d021203843f2808d273a27340ef8ab715662ac455a827b021609fa13dc08d1566079e0758343012e3ac40f382da827f023413d41098fca46343f292790f9e02340848391173d04263d8939d027e0e4408441df839e038209fc7cf011a18ac07087cf0fca02340e78391157627345d881c905ce0dfc065831f00ee2d3a070c08d27c203843e7813d8722288a070d3e102fa1434448808d12664e7450d87e5008603844f88563144604fc9b481df07fe1ccc2148a1302ba04f22b1d3e102fa1434448808d01c227c42b184fd143a111c3b5874307fe14643db888b14260da450a40e1a7c202343f2836d06d6284c50a83911446250c070477388522eb2380c6030bfa1c020efc04303be1e9c76787730cd91fc637387aa84ff0c7c078827e8faf0b6c37b83e2851b4a4414647d58cde0b6c00345278aea149a3dfcf4d0dea3cc23c4c08d173119c610d8e8e868703ac04683428bcb490c37a80b08a9302345cf43db877e2d3a196c3f507b50c9e19683270bca3ba2193c7890f1a3b9a17cc59523b5043e8a282d7064d0426046854881fb043c00280fd02123972087c671021d009e05281dd004e05dc17c47b5a1da43d47a989db1d91135691684d48943191405082348213128408447a587760eac3cb409588ae02521cec459007a179c24f839c8db7023436d40fd81fa03cc726467181f219c2087cef5021e21ba3d1d24b1cf50d3e1a8834f056d1e7e368920e8d4b19341e344a589ce1a94252479b811a2aac0e78a128f2f02345b443c9811a0f22338c4a11dea03b479a4669a18e42e436090c0896f14242cb84b685ff023417f44b7897212dc301848f0479198633886610d8619a2282c6210bbd04ce199832102650bfe1e083ab172505a68418f5d04a2409a090c927108a05a2012c34d0242165401241978fc20bfa090c1970241091612285048f2709144814405848a1012205c24508150f3e12283ce8f23091461440b3a3ae02ca2a2c545016514ae29580b28b9f09142e74783848a44d2212c24508491dd612293ba8d3f091434f448d848a123202bc24500ad0f161e280b289131224059437b848a0dea2d2c2450b4902a612280a88e73091445c41ef848a07ba396c24526b51c7e12289668cdf19bc059471d848a46da363c245193d1a361228ce68d1709149784687a84602ca341c245123119fe122927e8ca309143284679848a477215dc2bb016519ce9cb80b285e70bcc05943d987b202ca100c24504011966122935e8c5b091497945bd848a4b822c9d2c10165133e1229318899b091493d444b848a45ca224c673016509f613e80b283e307c4059427784ee02ca137c26f016509ce13980b2847708ec0594239847202ca0fdc24503f507e612281f885b70b6c05944378cfe02ca16cc2d9016510ae122868a878f09143464243848a090a146c28d01650a1e14380b287531a0c05942858cf202ca0fac1f5016507ce0f980b285070a0c059423d848a1a1a11bc2370165080e11e80b2804b073c01287f8832f065c2cb8025839200942d64121869a048417481c90752065e0e787f88243065c1a68203011a2e9c0e787f906da00ac390828502410ed62cc904485ff23fc2ca8043122a1cc494c84cf076a077c3d3804d0eea12c490e82ff086d0ed60218e750e723faa1a6c06d04060e443e782e883330f1c2de80b2832f02345da413f80861cc494c8e75076901b6036808d177a1fec3fc813f038e469c59b413f811a04fc4848ba6827f1fe40468b91069a45541c882e9011a26344c48595176a071c59b80dd175e1b1c24585610a32163c1d7876b0b464c2c408888b124a1c7c38e8449089618b43f58985099a065c0cc8659237e04fc215434d87220ba40468b9d0ac60d342ca8bb50a32071c59b80dd175e111c44586c6869b02345ce856307220ba41d783e5008616b40e38b3701ba2ebc2238bf30732059c985888b124e24b442288890eca0d3420e87e9043e381a036c39105d202345de836d005601b493c836b0b25001e00380b28d8f2fcc1cc43a9804a2b52101c08d177905a61f4925880db00ac01287cb0fc21f6c174808d177a01b41b5839912862ed40e49373144101b63638bbd05d200ac5d7812107d621a40b4894326162e445da81c9124a249c494892d0d1e28843f58845115e22242878509069a10745ce8ba704060b040a79205099a032c348872d00ad009604680250fb62ef2012c08d0f962cdc0368a2106da0dac0158399011a1ca456f8b9107520092036c7cb0fc20ba404687b10e520dac5c885f507320ebc8fd892d1112))) (q (q (ReplayFast.packedGroup 6 0x15c42be851b0016461c2bd8579097a1eb4101826f007e0e8c045806506ca02bc70985b91bf60ddc5c540658a36383404c8df700ca05161bb8b8e8117023428d800b230e2edc9d48b930e8e0ddc6f8400b8a36002c8b491f88017022c199800a801f02345d4400b81160cd4045804322d2115c0ec851f0a4215442a98555001e120c2408145037a054c11685070016352c6ad8d53077214d45c186ef1fbe22346af803f234a460432293b70ba609241178d4f1aaa44c41b8830506c23562005c507045a0c1c28d800b006235fc6ef8535035e224c44b852b1042204c5c789c5029a0eac00693f500e62d2a283cd61001637a20dec00f03790ee628d85710af61eb46ae80af011a2eda0a2c08b001e05140de8506828b0b040a2400f8116003c34c808d0772141c0a2c145001635821dcc699045a146c2a18b8f07560ebc13b8bb7007e05641bb939f0771150e2be80430c06011c2bd832103fa09dc1d1452b86e237a46bf8ddf0a6a223442c89a907730c846ed422d80861dea0a2c50700160512007c08d001d02be28d83650f1a1d1c2e140999aba38340d78d8c801f022c8b48043040615ec2b887ad08ae146c04c85c3176e0d946ae8e0d1c4638f4005800f075e00f42f8842f1bca045c446826f07fe460401f80af04590d961b284a31c4e1e3470143659aae1e346b04099a2d2022c021820308ae01941b281450af615c404580430f5a45a43a3806508ae080c1b2878d175207cc02381d90016003c251850708fa09bc2868e21008615f42bd851f0a42154c2aa8bbb0d5a389414f86ed06d20e8404c8bf71c310d9602187471c4e358401e82750bda128c00583b90a0e09bc01f42038af615c43d6808d06ca1d1c032820304da35821b2c51b0b862edc33183c11c19080e3a3806504da05166a585291ab5022e2ce84cf0086022a056c0ad0059022e2ce84970b3a011c9a981450a8615c42ce804703b215ec290824d0f5a0d94045802d040614aa2dccd911ac206bc70943658b3a4ffc2be855108fe011c2aa83650376044c9a6459d8aa2120c2b885638eca16b2295c5210a3e0c0c29541458a3614849df8145037914ae015815b0ac506f62b8857d0aa212042bd85790aaa4cb41b281bd053a06ea1b2c50f10d905162be85510aaa011c9ff847f022e05149a681bb10d90516023857d099e09bc2bc81d90a42022c01680ad05320a84021857b0ae21a6423a87ad0a3e154c2aa829d01ca14ac3e4830306ca2fdc7008d851bde0c2c0a242498b3a355c1248d528b3b09541258ddc8ac7360c70983131bd9151e0468ab68a87012c861424f849e353212dc25b04b9138e271825104aa3eca271cfbb04ce3eba0c2cf29030a3d2a249c8291e4a093c78643d987b2124c5d4425b9aa6096c6a64417864213321eac3d5082e09541278f168287050c55e432386464d82253c33d016a00aa246cfb3030639da207d0231eb2099c86f440788be116c7ad408188ba457401b808087fb0a4c931848c87cf3d8412a90848707218c1c143e18c06012c0fe42c7858e3ca41369086858f095c12a8f66804320c40108255058d0f6624980bb14450f2e7b690ff04ce40da1c1ceed1dd6093c77842c7849e3c4a0cac6650f5d029e0538378830b092479b417584b221920afc3e71e5d038e48482de8043008479440b983f207ec00b8542810f1bf4377828c8057021c015808d02be06545094087811a057c50980870f960e0c90b80430fa62dd42038599240202e427f85090a1e1eac3488b7116de2db45b586570309021e046808716520b1c0718174832b4e1c1c140e3811a0f8404683cb07061a9c5b78785010e2ca402187db07fa16bc3cb814516da065470a80e287970e0c90b83c38fb647f215dc2d905750e0e046838316ce021c59481c707b10e0e1e5808d07222dd41e1838300562ddc0438b292616249449487eb11fa103c5b6865b067207240e3841514262aac98e92510e2e2dba207d169079702340438b29058e02341c1802b16ee0f2c348869311522dba1e5c08d16d62ddc1c88b750ed60f0c1c1802b010e2ca41f587b9124a24a43f588fd12122db432d84e90672105436943c3811a0ed45bb4383811a2ddc070815f811a0e0c043c08702be05d69f0802a810f0234043815f005604245bb92170f9617e2043c08d1426021c164815f0056010c3cd8729273a453c3d28b6d16ea198c05d87bf1ea5021e0af802b011a0f0c5bb81750f2e1dbc9ce87e516da194c93c808716dd05d62538043033e0fec11b8175081d0f0e0af887d00550e163a0838482bf02341e583c30f3603745b784df09c6057a203c08d0fa647645ba43c3811a0f0c5b780dd080d0f0e04683c316da2424203c3cb0f350f0e1e5879b0ac602341c88b750b1e469c06d879702b61db483081b312262ddc2a384070785158e046869316ee14de3ed860c82bf057c5b643e187222dd21e5c7290f2e02342538b6712ba2ddc3e88871124a1fac1f08a13072224241e543e187221ca43cb808d094e2d9c4ae8b770fa221c416a83e1125a22240ad841c894f2fcc1b5879a87b30dac55543cb96da41845ba43b58fa20424012427f811a038429683b5079609fc043939d0ed21dac1ec93a887974e7404680e103be0f2c8a78ba88797010c04681c916620fb41bf8729053a2e2c1d790a2876b4e7404683b50796) (ReplayFast.packedGroup 6 0x79c37d86ff05b602a4225804305ba200c0bd82f7090e04343de889083cf0b6c28382db0fba1f8c072832d05fd05ee3ec817a833b142c969417b86d603920b4c7ab02bf1ddc32840a98fca05a414a82910b6a03941b582dd10da0b0416d82dd008605a44e6815f052a0a442da826701ca0a3c046817b235a39ac2bb857d0b06067461180a9048a025c0f3831d05fe1bf4103426789b623fc046939d067614b41da83e304fe4e0c81390ed04ce3d720b4c08d02be4e7402182dd05b60b0405881bd0dbe1bdc47f8ff309aa05a419dcbb3144a13845d5415f85ba0b6c9ce815f011a010c14980b10dee23fc16081bd0ad605a629683b5270609fc0b4415f85260b6c021829d02be104c249417585b645042aa82fe826706f4072c17501ca06b42bb856681cb0b6c16e804302661434072844b032a17f417b836f0c0e1bfc04685a50c0612040ef832717420cec5124133832a03942fe860702ea1f948ed87010ece15dc14f855b02650bde02380970122143442840e585ba039437a82f706bf463404b42f7832a039430086f70de21bd416d82dd02ea1554021848706be3fcc010836523b60d8417f82f7011a1ef442d82970bea1ff44484365811a079a1afc0e502ea0b6c14883fc81cb0b6c0ba804301620a441b28293032a171c0728015117e090a072c17505220a4c89d828f052a06542e6835f033e0fec07293b10e8907de1b6802a826717341b7813303ee1caa0fcc36d0e3e133c0c741ad82de06ec14e8f0e82eb05f427e86ff0dfa1bdc26d939d02ea15540ca85c500860b7416d81ad0816112c38f854b005602e426781f90776004c00a821501d21df41cf83bb0842129c22982211cd20c4c7594453a1fa114c87b44a7a0b2414c229c7870b39108687d8ec70442415a205c5c90c1614349ce9279124210f425380170a960c020d6c1950b9a171c2e282db0c0e1b8c229802a82eb14e4148804301620a440ba836f0fca0c8402181ad081105d61488195008605d437885fd016105d614e82970522155402182dd05b60db40ba80b10bca10820bac02b0812112c266867f0172102c26787750a4e0eec9ce87e523b614fc27e859d0b4e023447281750e4244022d3cf4d0cc6215a2cec3d9074e0cc41738ef1019a02622b3ce530b5915560ca80430fbe17142e485cd0cda171c1e9417582ea23921dcc4090771150e1108fdc8a0f0eec01543c3878640fc10c8ea08787089c10d8e8684a7094c82d82191d99094e113867083c3089c10d8e94832b141c1e182db09020f042a1836d02fa078402182dd05b61bdc37e850d012e081c1478253044e06522a1c36d011a1f940de85430a1a079e9ce82dd058211845a381e7141d150e04687e5037a23fc0ef8b508a57143431b45078fca0f0c02182dd05b6023424083c10a0e042480f836d089616940ef4507837a4e745128bab01761ecc78586f708961a2c1b686370686393a240c08d008612040de8bbf011a010c24087e5273a0b0408480e10a5a2ea41b681e689031f948ec86f720651186046810916a1103e207902087870b6c01581fb078616ec229c45303c60b6c16e939d0fca16ec0158043011a0eec201901f1e1604242b3445380860b6c3f2808d07762d4408487d721e9103e7f182211cf10f0e16d8043005607ec1e1840f08a62b849ce87e50b221a941f14453811a04249ce81bd17562d4405d85e2881f0b74201c08d0b760fe60708a24878700ac1dd82da87732fdc84043ab8ae619521cfc4610d290d96207836504da09a478643658f7640421b0c3fb24d50c3e81a8fed04423a1217bc5a7044e086c74642499fd240c41108e808407144c38541bd840606f20d7c1af0492360418a8d9a84930c2c1848d78837b06f4021824905ee0cd414642f7a7be15d41e187db0e7609240de804305ee19fc155823e85ef092412dc043051909269ef85bb0aea1cd41e1422f84b6097413082671b3108b63f487d3169d06f610181bd135a16ec021921707861d54335828c84071f6c90b87c2837b26b40de87db0df21f0c2dd89ad0c7218cc0de87db0e0e1b9415583d7227e18740f7c043049906f600c81bd0e660f5a0dec7db0b76010c8b381dd03b2187405841af9bda36741878d82835b149c2d64147875e285a0a2c1ad080604ec0a38873035a04ec0a380430eda0ebc0a28a3b01320f9407090e100da289c168841d06d21d843b28883145643743f587b70c4a0ce41ff8453146106b609d8147134621cc46183af038e28ec07087fb071a289a0a3c9a3028e02345118a15144a0ebc0708a2102a70e345074147811a010c0bd8a230806283c1d78a2501320f9407090e114421d9426590dd083a18944408891107618c44ab8a1c828b071c09dc08d13e102be3978a1481331ec407083910359022e2c783f88107023449a406f883e010417b8ce111190196021806f0116146c2908083277e0192041c57b0ae2181c98d87610f5501962bc85710a36002c8c3806f011612f42be857b0a3e1484032820302760c0413780828117133413e406f80860ccc190833500ca09f4045803f011a01ba045c60304fa07f400a857d0af61cb4148839e80df180c0fe802f0afa146c00591870af6075411583a30116380c3a38d571bda360c0f7841f17362d2c04f812700de01e40a3408b8a3609546ad8d4b1ac23554294814480cb)) (q (ReplayFast.packedGroup 6 0x28e0218f9d01460522020c04300820394761406f80a606dc67688d68083010c020806f016203ac1208f9d1e9a0274121811721e2099c82980a3052a43fa165c08d0925099e021804100de0a3c058424380860b2c87b806f0162406402081d384360526147905281cb010c1208f9d00de02c4020828f20a6016414890df052a43fc80c8f4d013a03ac061c21904ce4aaa037c04300de3f44020871f05b1028e02c8a8280df010c061804127c2039414780a300de045c14d83aa80df010c761804101ca0a3c05190f720f209040378f9c81cb010c06182411f3a3d3404e804101d6414c02c80e521e2045c7618183137220048d28815256643fc14f820526f6033a072c24109b6046c02182411f3a3d3404e804101d606a416c862d089643dc33390e68187010406182d881a717f49b340c3808601040618ec3022e43c47a682411f3a18b422590f721ce1a240d485168187010c1208f9d1e9a027402080530062034c87b85fd018641e4137828f052a112c34181fd20a643fc87380150096074c309841f1fa21e4c190910121a217c4093870f237e1fdc31f88611a36090a061c04301a643dc2fe8f4d006209047ce8053013a03ac9b38fd101ca148c3b191010a52439c8d491f90642126486881270896075406140e581ca0b6402040e58086034c87b85fd26ce3f440ea8f4d006209047ce8053013a112c341879321ce0c1c1909101083e434409387e7103a22340a480790a69028e2fe81d900824f8430c82d9052e03943af80a281a7010c1208f9d00820884829828f20f201be03782d88187030c40688090fde4604069406f8086112c3c9871f21ce44047e8852900de049c86880b9864202e2020c04104b50b2e02193e10eca1d8c88187a7056b06f41f14041808609047ce909d05ee414c0e98059056a087410f8ec321ee011c9ff8497066617f47a6809d0082439c23d83d1252d0ad6021909d056a43fc1778043213a09047ce82b521fe03ac309884f27c20b2a17bc0430a390bbe35d838b0eca440a051c0432206028c22983e2856b010c15a9053054e093215ac41b0086093402190f7008642741208f9d05de20fc40d805901d63d3404e80cf036e0aac86f424180860bdc84e8241056a1042120c04306ca044c7618f4d00620bdc126828d213a03ac87f8539071617f415290530a4a087402a82408a7f06f41a6441b8eca106a1b2c04305ee106c878853906ca1d9487b453985ee106c3e593e101d606f4036441b8086427420d910287572a743f442f78526010c7a6811521e2044476180eb0162076416c82a10532036c14e844b20a6437c87384b90512127c87b85fd0b56175c2ba83ab24d60bdc26445278eca23fa292c18326ce3f4228ec24d213a0a8c20845178e3e3f42020c043060e107c19083330a2e43447e8812700821fcc410808d0295145e02184970666256c88044118822437a285c043043a13561529052898702341c88a23037a2894070809900da054c48784d514360db42c7865b0132023401583f30985141626389b289ab02341c88a2307d6026450f8a1d0d264f3c496888906da00ac265941c82a71ca448b808d144a038404c806d07220dac5118a15028e054a25fc1bd1449129e179802a87c71014012432b865616321a3c553068d095e02183e281cb010c12680e5008602c4126825301d6112c0de8751069a1d943d3840500ae14fc844825504ae3dba13fc27f07fd04064a58565020212fa249c03b0f4510163e987d1074d0fbe27f84f911210f6684c861b213d0eee3b2902e83f32d1c5a48b4f03662d4205dd14f27c2094c0fc87e500564e7402180bb0a46124c14684050c9a4f4c1e38525252a1c8425393e106aa0eec1ec83ee894f07e4021828d273a124c32683c7005602ec202852327a614943908601077620dc9f083d8892707e41bcc04306f102ee0fc939d0032010c24984050b9e02ec30085df0c9a0de205dc1f900860de49ce849303f21f9401580430c9a0f1c2ff92951fd6170c1dd8525094e0d5426a80bb116d1356785831b1df5129e9ce85c30056010c9f083ff01760fba249c25b03f31f94341867f0ece156c3a481f906dd12062ff8420848b09143544169808616640b44453808616643f844218c9a08f21f3c80307ce09b412b8f2688270dac33d440f81fe07b2205c08d017d0e7e1308e5884c7098c1368e4c8717427487b86b921fd06160c285170a390e1e8fc9169230d0d9636086cd213908060238200868f154428f850486873dd40768efe86770a3c1a3432d865a1b0435b9036865b40ac356902c85ff0d5490442f78da21f22019c033006e3bf217ac183070d0b7e0218f5281ef02341678b47169e2d145a58b490b1e03da00dc043033e0fec17a801b07410b763b5865b0be50b2e04682cb07150b6e2cd879081730d4405c427f828204ea133c83f10364aea129c0a905bd09161ea86b50041079e83e82511ea1065600492ea82f707640ee813082eb094c2074057811a015a099cb3309ce2cda054c0a901ca180c0ca40e582660dac09982dd01ca0a4c98f886c81cb039437586e90b610396072836b0265039607282db0152112c02182dd02ea14ac225862d05ed05d604b87c100eb0d0c09d8891011a01e403a40e582f602a402182db02ea03940f387a7066a1c720f3c2db07760bfc196802a82f7) (q (ReplayFast.packedGroup 6 0x1a5e021877c8913010c244434580860d122ecc0430bb1185e0218616863b010c18e45dd808617721e7c043079d0d6e021835a800f010c00340b3808602ca2a2c0430a89032602180c886fb010c1be46718086215212ec04304b9088e02182228713010c1c44179808605e2086c043021903d602180f48cdb010c92a466b8086227211fc043047d16fe02185be8adf010c2b743d380860f4a0ccc043033107a602181e88ccf010c389466580864412141c043050502d602180b48cc7010c7dc465580864c1a328c0431d6d18e60218ff28c6f010c8404633808649aa318c043120918ae0218fb48c3b010c367461b80863c72306c0431fc1182e0218f4a8bf3010c82845f38086405a2f2c04320ad178e02190ea8bab010c7a345d380863e5a2e7c04321b117060218ebc8b7b010c83945b98086425a2dac04321c9169e021904c8b3b010c871459b80861eb22c6c0431f31162602190e88b07010c879456b8086427a2b3c0431d89159602190f88aab010c7a745538086441a2a5c04320a914e6021901e8a4f010c80d452580863fc228ec0431e15145e02190128a17010c73b44d580863bea262c0431f99130602190ce8973010c7de449380863772231c0431fa9110e0218e688863010c759441b808637fa1d0c04307411046021908c881f010c75d43f9808643ba1fbc0431d810f8e021909a87a3010c87d43ab808642821d1c0431d8d0e76021901c8737010c820439980863ff21c7c04321310e2e021904e86cb010c7a443578086393a182c04320290bf60218ebe85ef010c7e742ef80863e0216bc0431d190b0e0218f30851b010c752426780863e6a132c0431ef109860218ef084ab010c1d1424f80860e6a126c0431f05090e021903c8483010c83b4231808641f210ec0431d39085e0218e5e83db010c7c541d7808643d20e9c04321f907460219058833b010c7644171808644220a4c043214504de02190e0826309841328000821f098c75641058cba0002078c50904a50396021819f07f60e82058c043016100fe021803f06fa095412740d1811a2d0a040c221010103163a7932e817f010c327836906ae0d44059815a814702340708b508107010c262404180864a1484d8217202d00e60218f1d04b240f2000c0010072020a000c0430146010401c87fb000243fc04682d1213a0a7c15090df037a28941f583e507d2243c48b83f71429028e0de8039008202341fc4039808600e4051909c8073010c01c8f9d00020a8487f4039808603bc7a64001808600e48788f4d020e000201cc0430072427400080a3820a3d32000c001010701040f64039814600e4068826e8073010c83c804300723b0c02180010082103c7a640398086000405181d90082011c1298f4d01063e7404680388107023450781c90d2a0a741db40398086027c051838f01de212c8be80bf000600f424c92a521cd000602180410072094c0728f9d014609bc83c838f109645f47a6809d01de020c000840a8107010c01c804101ca3e740518f4d01de094c1379079071e212c40d809d019e06d4028c4c310d900e602180a3021e3b0c02380e51f3a42747a68041026203144299367060e0c847e890d10352049c0eb803901e2020c04e91ff101a207c3f78fcb00a2060404840c58086028c0728f9d213a3d34078810f1d8604c434880410b8a17f487b838b25460314829413180860b0c84e410f808603947ce909d1e9a03c412680a300a608a410e803121ee414c2fe861905464d9c16180431fa203947ce8f4d013a028c0ec8691046e08ec2ef810f06420d4417e410f8086437c020808321a2075c09388d3102e033c0da819d08861d2a072c04302623b0c072909d0a160932072c043014604c47a6804101ca094c087826f20f2191404f8231108e45dc02185fd26ce3f4405487630c7a440422b87650a6a439c89f8462821f010c02080a304a63b0c14c905300aa043c7a685d105260a7483c90df0c8a027c11888472342083419f834121a20c8492d93fc81cb010c0988ec321ee0884072413180863d340518131026e0104129826f20f2027c87892b5109645f40218a7b1fa200e408392bc826f010c02080471c1a427412682a520a6087c0b890f68263010c7a680410146011c02d809308fa43dc098909d049a087c26a41318086028c020825304de41e404f804301460104129826f20f2016c023809308f2439c22b92b5092e29ec42391010f2a3f42087c0430c260392051c0a3021e010c051909d0262010c1548410821f010c14980b081cb0a6482940d18082094a061c4c10e45028e0218f9d20323d3414680b101460344761804300a603b404e8291051e437c061905281a3010c14680d10dfa02c4020847d051e025c16b858920a616f411b829106d6437c18290d106820e6402187650ec6440c9d987a70809034602180b1051a406487b81d3008602c4146828f0086406487b8f4d00760a340209053256620e441682532389028e02181dd1f3a3d3434890f101e613040518ec301a243dc54e839d21ce0124020810f01522a4a068c04301463b0c0208f9d1e9a43c407980830982077401d809d03a21a44147905300b2034440c881722ee1fbc40580e521ce12e424f8a89086203040878137008a3f42072c527252d028e0218f9d21e23d34079809d008643c405182190291) (ReplayFast.packedGroup 6 0x165420186b509120394134801b24de172c16d8293090109a6201823f0b2a0234511842503af19740eb4163880602344998197080608fc0468a1b144a288c07389f7143905160a2802b011a06f451284030a7e0da407bc0f7142905160e3890f011a24cc0c084030a7e065c0de8405144a058c50a84010289097e15682a106f109260468b32847f06f4012422d811a2aca101c08d176507e638282ad03dd07a6470806c83c316fc10381e904d207820f4c2070b7e092413686291c95002e28d800b230d077e04780d083af0f0400041d184a609ba0e2c48701a106e60468b8c836745a4068419ba41603420c8cecd07ee0dd4750415983de0de4090c6030d09034604680d1037a2e82068c39101a103de1c6806c81a3066c0468b9d0a92048407b819116f60fa49858925125a1fac4448159156203441b6833900562e5ca0e890905aa22420acc549011a03dc0cd81591739064607b819b011a2e742a4836b02b22ac207bc08d01ee064455840f7811a2e6c0cd8b9d0a921dac09080f70f6e00ac0e388f10e5e2dec03a82e113ee0fec8d388bf0f1219cc44880cb0949066e3f2927903be06460cd854882431f3c3e881091a0d03de07b808d173e2e245ce8121156206440cdc36b06da09ea0c8c08d173e2e2407b8b9d02422ac41b6802b037206cc1d7808d12f20fc40cd881111e2064438d93470bde09c20dcc08d06da00ac1d78569033606ce1b58b7a82b31a3c04681cf14320fbc9d3878901ce2e5a090c3af011a073c0e38a1911e2242406e8b9703661e2207bc08d01ee00ac5cf8b8902422ac41b5874304f504860468187024103de046836d01ee04863a18b9a81ef148c0ef40d1811a25e40cb892f0dd600aa051c7b10769006e29d877702ae006a03ad30b02ce0482036c08d072206f403a80d1169e2d443e7806d03724e7405187e50a5a02a40a4927901ed01b65a78b510f9e01d4068806d141e05649ce87e50a5a13f45a381d709d62d12036cb4f16a21f3c03a80d101d6037427f80a300da1a540e38aa70b621a3c4848b4b168e1c5c32d8b45000210a427493830b3901d60de81e90fd207440de81e902b206e40e281f916a22d1403a8909168d01d63f48b4f0932196c2748075078210ac0004075969e196c3e780750da61a4406f82ba83d306f410181e883f307a40de81f90407072405141f9969e06f45a886df261624b444481e907d61f3c0e281c7283a07dc55341e9837a2d445a78b250e5e1b7c9858929115e07a40ac80dd037107a6592939d014614b45a38b45039e2a9c53989cd0196053c5a441d18d5605640dc81d10e4a2a9a0e8c6ab02b206e406e81c70d2907160ac81b9058213fc9a441b982b224243f481b9082a07e20dccb49169e2d443b5822d0fd206e45a3865b0a0906e6484815982b2283c1b581cf154d01d65a788f90fd6418419c8b4300ea129a0accb510dbe0fa45a78a0f039e2a9c985892d11121fa4265822d169e50740fb40d181a202341d78b4e826f128c22e860a82031704251835681934fcc06481010f1a0fdc10f82d682033a6410f8ede81934f6414640bb808e096a031c0410736089430640198032018c04385b0803302ec03180a90202056400c815b046e0de203ac08d07b500669f080a900c61aac00c85390292074c112807505050066080828502b200641e28767263602a491780630b7604dc93c93d30ba23194064413780c616ec054846106be088a080c0630152096a064c22308c1025e11b815a80eb17a416f81c5093620d40e888cb054e46f42a9406b86a214c410a4063a73a018c2ca8c230b6d018e03180bb015216ec00c807527fe011c381870b04061a7434d850d07a6025c035867706d607bc1bf823705562fdc0ad81e908c204da03ac063017602a403a823f00c602ec00c823b046e1cf431a810080eb4e748fc852b00c602ec0548019047e08ec11b8239020218d431784530bbe056c28f80c90a26100c1c4865305520fb403a40c984be032420141018152006438182030d3a0ab420183d302b60e22031c0bb02b249e400c83c502021d9c9e985d1050a4c6c054922f04ee214c21b91f90a564d4c009801508aa157417185b10dba144c15c82b70372018a080c0bb00320f14142827724f2056442983cd086e47e429580a9005618bc36c86ef27fa0a043b1866f23b6005c2ba8719069e0dbc9f086a908061bac209808d020227aa1e6c6ed01524d4c009801500961be41e693e10806032430783888df31bb49a98015017610dc8fc852b00320f140ac80a900ea16b42b886f50ca703ac064838909fa018a03ac0a927c2194c201807501ee0a32376c0bb02b200ac2dd86ec8deb4f8420146ed82120efc1d344139cde1ba418c84131dd11bae1df85488dd33ae4737830b03391b9615382468dbf02345a046d182e605b4180408180aa0202240c08306f2096c3cc84808cd3171c86943d98cd2445c361911c8087010c1ec46cf80862172122c0430489029e02180a68d77010c3e0438380860e0a1eac04307a90616021818482f7010c0bd46b58086506a0d7c043035d081e021820689c7010c271422f808608ba2c8c0430b210f9e02183e68773010c1dc436180860d82246c04309191aa602187b483cf010c0f34021808600821e5c0430795021e0218086864f010c19346a78086216a352c0430fa9))))) (q (q (q (ReplayFast.packedGroup 6 0x74411887992812091405b41d184a2089ca078833100a4fec1268197822a094a086c10d032e12d48aa41b181f203b41b241ab81ea006a0cbc165030b476421541658152002a0b1c48301a1048e2d78c7f08550466373810b8b3e166a005c1230232002c08587510a2600040afc39100ad0466005800103de042c0af81230a2211dc11f8117055a04620afc00b04b6042c8c493a7230d002e00583790246065c61b819701a2002c0b2818500c6057c22e8162832f048c287810a82cb0e4409186ef0216142421541238246042a0b1c357049608720afc5d5049616f206cc37b0c79002e085864d02ca058c0cb80af023a180415280a501b24f2c210872d02be06ac005825c8357082c3f681e9009e06820cbc1630216065c28487e10855065e0b181650c9a042c075850f0a1203449e5842b1fbe18042ff80830ca2018c1eb86cb0699058e0b2810b02c6144c08e82ad0e11058e0b2810b0de602bc08e939d054a058a0b2c10b0246042c2fb864d0dde14249e5410b8036065c08581650035065e164828c830f140c06841678d5a159c2a583490b11045e08b856b0d861592031c28d00c60f8a0b2c0ff0585058e08e81f90c020e4c052864d078e037c0af87990f3a02ac0b1918903d1058e08e81f9014a1cb4326820b241a44f42ef8719072e16120a9c3350b150436086801a828f50940a2c25b0bfe026209ec2a906f1046608c813c82830cec152813d89e2006a09dc6110436497a09cc2f70b6a14a41e84135842e0bbc10c8264824b08841cd406388ba16e2020c04100c617e208bc6b30d5a0f8a07bc2d70b4e11742fc40af890e1b3c06840a1862e06c2049c68f070d00de2068ecc806700dc22582530c163d6c0198f290126395c63b86990d8a045c26786071ece185c7b5849d0f1a3dac7ad860b01420ccc78040a1826a06ac2948ba90976170a049c0370c16024c3ba867f1e0204ec7b540938642024c7b3803708963d6c7a18333066a3c0417a8f6a812700cc794803708963d6c30184cd07c23c0405484211fbe1e1424c833506423dac4218f42806700cc4238819006e094c22581531dee182c11582c70d32395c02984cd014203ac06781b71eae0a7c7b48145094100ce01b82530896054c77b860b04560b1c34c8e5700a60f840198f01099a02840ea8f5b083e1fbc093813c806f0b641378f2901263bdc050827d1ece05048d48f5b0bda107c32181d50c16006c0578f1f028e016417d8847234245dc07b8e57024a00dc00b804b0fde3c0409c8319061610bc7b58f4300ee4a7419f820481ef02bc78f81470282182c032804708ea3dac18683191e863c041aa818d0a5d024e0a091a904fa3d9c1378f2902a602bc78f80f702c6024c72b416382c605048d4815305423da41378f2904fa3d9c32180af1e3e3d6c20f85ed01ee213446c870d0c26211c8d08147024a015400b820d06060b947a14163828246a40a982a11ed209bc794827d1ece190c0578f1f1eb6107c2f680f7109a23643868613108e468414e824f0126395c0928055002e083419f830082a704540888f5f090e395c20380d08283050478f82d9015d051e015814184de3ca413e8f670c16050407b40af84a6182c0e88f2904fa3d9c14b8f5706ea054c4248363015e3d0c0b18147079207c43c2878d0f2e199c7b541639e86182c18381631ed60c64780835126ce17247484163860e0ca41a893e8815f3d9c794860b1eae0dd417080af049e1e5c186830b1ed6509478040af8c160ddc183815310920d8c0574153a5fa4ae47b482b31ded051e129860b03a23ca413e8f6706523dac3c682971eae0dd41e4887923024bf414d8f68828305040a2c377027b0c847a1412584a646a47ad8037083e07fc2e481d11e52075413e8f670c86182c00d813d06e20dd41bb8f571e860a7414b83031dee3c7c09280a10f4104f68d48f5b006e182c9a28f6b0f1a07fc2f085c91e524f8c423884922ee0d8c1e48319061a3c047a18e9106a20cfc78f805513aa01dc21785232781024e423917704a60744794827d1ece011c02d934d0126115c09e814108ea46a47b58f5b0a6a0634780414190920d8c3058307015f02bc1e4413d8c160dc41bb8f43058a0ca47808f6b064204ee18c802a81ef190c30588cf05f60dd477b829d1ead02be3c683351ed5026612d935106f1014622680d08037100c11f808d015e245c0de8a25027a03dc028813d011a06f45128099015e245c00d815307fe04ec1b4802b02ba061c13f8146827b02bc48b808d075e04f2057c08d015e028c25f40af811a05040578a150e8212fa057c08d098606f451280af10d9050604684bf011a051450a80af121e071c1b5813a815f02bc046801b0e520da41ff813b005605740a08423028f118c3f08a22828b130c09d808d097e059c0e3890f00360fec1ff856107d202bc20d85a3011a100c11f926301960e9448383851436249c2a7916901a2111c50f8a1c815f014400d83ff0a3202343978a15081a1064201823f0e5244e44fb88bf0276059450e80cb0ac2168406b8a250e82251448389271436153c8b4844701a101d61df802a8037023400d891700ea288c0a38145098604ea03ac403011a24cc0cb401b837a058c0cf808d07f61ca409d81bd144a006c3bb8a2304d202cc1708075015d006e04681bd144a026439483fb033e) (ReplayFast.packedGroup 6 0x994076801b013a008c28b8165134a002c05783050e72116c24f859901a20a54a0485270f32030c1ce88190be2488a017c06d007200bc326804b00a60164011800f134a002c10c81e504a60a3c14a8207026a169c2a586c7013a126428480bd071500be029804b00720594007805900160e0c01f80ed003601b411382190ce200bc14d87110c3213ec171864f0eca1d2423881228097002c0cb800f0072002c149805302ca016401180af0c72040c00d804b0eca1642029c00b00a6098414c8059001e147430d821900aa002c0298261004617544d2825f0aaa184c104883f100a094c075811500fe116c1b240538202014c007851d0046175401c816500b2019422b845d0c161c4430d821900d9019605b801a80a7472400d40398002008c0b280b9001e02c4049800a801f008c0058039001e1bdc37880ae801f00e4011800f00fa014c057804b0eca0b7a029c039001e016401185d500ca182c018c45d016d003e01c800f00b2002c018805304a6019401c81850016008c12991d9096d014e011800b015e094c07581150ba6099c14482ee8063002c02c80ed004601bc0188039001e030406880f700a61c7c0e584cd02f214f409c836d00f22ada029c05308ba08842a6883f100a01ec0c183e10989030602c80ed0036008c037850f015d01be02c80ed0036032c01c811b00cb180c02bc50f0a120362025c7cb024500e600780590046002c0008039009602bc03780f700aa015c22e813704a6182c075811504ce02741488697036e033c38f879310320bdc3d483d080af016400780230096002c0008039015e01bc07b85d50b6a015c032406f80de17542d385b500ca03ac176406f84a603ac08a806f04ea225c40380c104ce0bbc110877e8183027404686a280df182c1a4861a80cb006c07682930ba5015e07581150ba6027403782910b9d012e005804b0df6257c129404b8bfa002c0fe801504a600e400080230ea2012c0b4805680971f8402b4039801601640118001009600e412980eb00ca02e63a8815e80cb00042f686ab0dfa0f9c24e84f280730004007803900b20314110806c8097175412c85bc801f0764005828f04a601940608513052e012c009820f076e02e412783b911de003a062c24104b2182a025c00b051e094c03280c10a26045402585c5042a4c7c303829b052e18dc00080230172093c11f800f0cbe4f14062857f0215031626485d68097002c147825300ca030428981150002076402c81fb03fa012c2b7818301720cd414b823f049e197c007866b037e03c41dc82150ee20312078c21106ce0464116400f800208fc32f865d0a12003a060c023015e17f434181fd00261c9a032c0b900c902f622d92610185019630181fd0026133401180650e4e02ba032c00b051e0a5c127860303fa005c00a8013053202a403280f108560dec9e58599042a466498f81a480b3002c1ab80590d761a9c10e809f017a0b5c1f084430536159c3228297017208742188345046a21243fa89a903960e8a05ec07d00b2087435d86a706ae04342188167017a0f8422140bd87461c3c01185c10be2180c20f803d0016049c18980c10a52126405e814b0d1a20942b3864511b1059e02c86a70d76072c005410d80b21a9c20b86ba8183008c2e083a301d6027c01e8eb5112e204c0d480c08203032c07a40598016094c080800b00b21bc43268739052a1b1c27b8291081e159c149821707fa06dc11f82490f8a1a4c1d8405986ae002c0808293042e02741fb8253051e03ac14882d7081e016430881b7019e20648d0810d041a081c1a084cd064210c2049c0930035040600581a700460d5c0008101035602bc37f83f7051e0a540b3823e8357002c135850b051e0b5c01185c1007a17f412981fd05220a4c075804b081e085c2218059013a06a40db87530181069e0058357000209ac2858023020217042d281a70bfa094c0fe87510096170c22185290f260e8a0d3c19d0046000400580af07ee1afc1298513047d0436149854d042d008e005802304a5024e14980f4804b0bf40d8858c8047002c0548023004a024c225831f0162002c147806d0eca0782049c023000208fc32e865f001e002c284810d012602c2086c001052a112c08640258046000411f844b034e176401241a78d5a1abc2df875f04ad043618e86b1004902de28780d0804b1554135852680470e44012802302ca1804215823d096210cc21c80b703fa1a9a05bc0d1089619a431c845f004101f6129800a804b008c0b2860100160a4c210930f096210cc068807d003602dc3e2802480fb18040058165261e12c4149811a804705943008023230e10ec258807d23b2108205bc4ef05fa06c4277858c80f301e4036407d81a218e41c886a708be1e0c31e8020805f090c128861a80470594300800b08ae0434258869f08ee10ac1bd865927964c3c9e1923f23f21664373864b06fa1a9c00a8017005e1614011851d00fa03fc00d407d8a3a149404f86a707aa002c075811507061234029807d1002460440a84a1019e0dc40da81a4804710ac2cc800b261e1a9c010869f08ae17a411380b709aa069c075811528120e0c3cc805303ce0c6c01141a780164c3c01086a7044e17a4215869f07aa06ac14c861b11ae069c41c8245105a1e64a0781e6816f0084353842b0b32115c00584e304a2)) (q (ReplayFast.packedGroup 6 0x18040dc417d809e136c03c817d0d5606ac16a87d3084e01b43128077043a19d447d86d70daa195c32d8691041e06743b283f6841f24ac9478049004603ac0e4805b0162175c14883b282fb136c0278427096213d42a280b100da189403b8293052208dc10e800f113220ec07a811f03820724124895702f907460d0861c8087074402186cd0d7a15920e9c1d30d860522027c04f2351054e1b0800e809f013c8fc859502a5013e0278609041d0876232854108d1085e85e83e30f1a4302107c1b302d24fcc9b388ea841b02a411f420981ba08fa0fcc03d03f1081602f8090811b023497a41ff811a4b720cbc08d032d050e04681428267023409941fd811a4e7a0fdc08d0d1107e604691fe829b02340a64003811a000a0f5c08d1701079e0468bb883cb0dd443341dfa11e0dcc85241d180860fe435c8582810f17f4043410580f2141c08241bb8ec2198a0dcc1a704b506de03785aa82fb06f41d840198fca0062003c5c50b920ea400340db939a08fa00dc1a701b6006a0b7c5c50b921a920aac237001d0476397800e81f70bcc0074019803202a406e811d0e161c24323869d0dc61d9c2ab80fb0e79031677186c11db9030e06280c280cf019c074410d8c2a1cda085c1a701be006a07dc60102c903ce11983c90c7e1e1434240e7822e1d7406840e18eba0252035c32106a240342e485c500d5023e3308705047d003e04780e1037a03cc1c88079001e05f42ca80e70b55003e036839100f2042c07d800f0ac214640de80e1080a16ac24a8573021a05bc070865b037a03cc00782d1038e2474445930b088a24a406d84d311fa4c740dc410b81c206f40798065034a068c0868155037103ee07081bd01e6003c3cb8079080a056c21140e1811e08fc0de80e101e5023e0e7800f801e06f4079400f8216003c11f836d036d003e0478925072201e498581df001d023e085839100f2023c0dc8a1f021a1fac0dd833881e3017c075408f8216023c3a081d0811f1a4c08580f103ca13bc1c880790f9a1dac3e384e5125203ec47e808f0da90796085839100f203c40f281b9095206cc08641e582160e4403c87cd01e201bc50f80510b5604342b8857303ca196c268869103ce1f1c49488fd0da60b4c03641e782161cfc3a0855d02e6003a0f2c10b01e213b4270823f139a06e20f0c7cb18fe10120efc36b0215072e3ae855d01d604c20dbc7e5003105f60468b8e81cf068c0d281b901ce04320b7c369001d03c603680f100ca16ac2cc80790b621f2c2c3857703aa04340de836b02fa03cc007816f047e247432d83f3036d03c60ea810d039606f41b580f10b5616c40be8577047e05bc2748bf708121d9488541d5834a1252078c193034608fc0dc81bd072203c407941d186d6003a0e5c625037f1bd411f41bb86da056a0dbc36d0f2d05be0b780db037506d602881648363014426b40eb81d61b820d5c0eb0a290246075809081d303ac074411f81d607aa00dc11f00350226044801a8353077c00d41a785b2006a0d2c5090035068e27f801a8327144c00d41138226006a06fc0df0035036e06d801a8223044400d40b98172064a02bc39100ad065e12c918a81c74e7407141858f02068a0a0c28f0281060e1c8867882f70e44215417988ae10ea0b4c4570881059e22b843c81a31214068416588fe03420afc47701a1052e23c80d0827310cc0684137886a034209ac47301a104c623780d0824f11b4068412388d6034208ec63b01a1046e23d80d0823311f406840898112034208bc45101a1045622780d0821f02345be410d811a2e2a085c08d155d040e0468ab4820302345bf40f9811a2eaa07bc08d157903ce0468b94804f1d34013400782f6001a005c3c1001503c620282dd00f103b618786a1044e176a06ec50d01a103661c88078819f140406840c5818a39440798e60818b03e40818ef281873e847aa80ed1d95030608e801a8043121c06880c10186008475440c388b2117c75340c1890e03448598eab08b642a203ec07d001502f625893c281730eec10c876520bd02de047823e815f10340ba409384ce03bc305408f8c4a01b2025c08d009501fe2ee81310ef2182a03ec10f04c60e7a03dc6030d1501e604680791576071c0e782e7003603741988bf30a6e469c06d8b85074e2e4c2fa856d076a03841749327077a0b64068850f023d01e61b680790036072417381bd074e0ed43948b9307ca15b403682cf02b61074440836b107620bc5c2407980da01e417381bd074e03ac07082e9076a0fac4848ba905a20dac5c2874100f60344928850f011e1c5c198867d0bd64cf48fa407b8e8203ac07082e905a20fac27492150c4a0cc427f80df10d61a449b6407992122ea4075816f01ba0cc40de83a701c20ba45f980db170a0c941a580b680df13e4068405984760de202bc42b04ad01561bc832104a9014e112806c809713b42738ba2807302345954031811a2a92017c5070015008e08b80008043429c22e90b2801f02345bc400b80b2003c029804b005e0994076801b023600bc007800b00a60164025826501da006c0118517007200c4010403f86e20c8a01cc0390bee014c02c804b001e00bc13280ed0036059402b400b80a60164025800f005e0994076801b001600e401f864d051e01b410385090d8d00fe01c864d00a60164025800f005e) (ReplayFast.packedGroup 6 0x60c030822f002a01141e7815106790186183875b00c100be02c839100ba038c0ea802f0a0e080401580830de608fc166839903c601b202cc0e304b60164316807f273a02dc067405981c60e4403c81d500fa4e7411f82cd00b101769ce82b480b3197407f8f38809705040f44029875e01e2012c44b04b5002e1c8800b00f100666f08de30d6e379a002c019034e02a40098025000a00a40d9823f002e013c277804b02d217ec0368641009b016c075404b802e1a3a014c019000a0a4c0098017009e02c434793c2800b01b400b8019009600640d38013002e00a4027802501720014054823f009a016402e9029205a3dec35680ef0d0d017600b91d900f200640d380130052013c01280b9000a02a411f804d00b2017410d8db9071601c63ad83bf00c31d740fb809080bb3e9c0778f5e80b3046c94b875900c203aa026c8ff205e417c89088b3252e086c1438b052225012e054823f037a0782014c019015208fc0d384ef002e06c40254025803202a411f81a7002e0a6414b802509de06c402681c10051013600c8299002e02a411f81a7004a13bc0d8804c809713bc0d9804a809b08fc273813e80530724099402580320a3c14c8013034e005c02780b10c0200a421f93cd01e20092014c04f00320a3c0588601052e0a6400981a7002e013401491850a6616aa014c04f016218040ed801702720e44257844900b2030c014800f049e0cac095805d0426177c38a81cd02c101760d080ac80b30634102404d802e1254026402588920e4414782970532076c054823f034e030c0028025005209e4007879f00da01e403983bf03ee050a026c019002e013c14780b10c02004c8c28059009a01b202cc013009e006414780b10c02461428d80a90722017c098934f06ba0852026c523051e0a5c14c81a701860014012802900e209e41a1886700e6003c97e8633108e238c40f8731029a006e1df807880270064054823f034e005c02780130092006c14c828f01620134002827900da01cc03b8137036206f48ec8143269e1d5a026c4ef026e06c40254029800a0794012401b802e47640248019015208fc0d3801700da006c09b84ef0561006e02780170032069c054801b00da012411f81ab005202e40024029815208fc277804b024e06c4268829326aa02c200dc019015208fc0d38017009e01b4024864109de04dc025805101a1006600b804f00da013400c8049017a238200cc017009a029c02780590032006c10583468037005c0278059016a00a43ae801a8053029c105873c8037006c036804d009e00640208017016a0e4405380df0aba045404a8379004f0db404b401b809e013400c80b5002e029c02c85590ab601740c586210122006c01480dd06b20de401382bc8053062c02e836f025205fc014812f0dc60cf200cc017009a023c05a80a7009e02bc2e8821106f203b402f9371009e01640ed873d072208dc2c9816d025a038400c81bd09560302057c017014e02d4027805903b61cf407a805f0bbe085428f855d015e05da07ac5590aa2187c06f40b5802e0134036804f016a2382076c04f0a42164c1bc40e58d021c2411f40df8aba072c0989315087e037c9e640dd8416177a026c017014e013c02c80dd23b203b4026825b01ca04dc00c868481cb03940b382f902f103b600b80a701da1a3c8c240ed802e03963b288b281bb07741bc40c18722026205ec049016b0de415280fd018102be11c8378814f18042fd808e802f01b400b80a702be052c02780b5015e003c06e88e1053e02f206ec29b0dc902f6470820702ea0a541ba817c815f02d4053801702be052c0278237048e0a6c14f80af040d02d602780a702be052c05e80dd047e02d4032806f037a062205ec0170156005c0278198802f013c05380cf01ba01941c8817300da09cc0c980170afa15ec05a823f00de057c0a581bd017a062400782970741005e0368017001e0e4405ec0a701ba0194067815f0296013c03c8173017a0a641d780f4817b0ebc10340178c0202d405380dd047e019403780cf02be048c0a5804f046e0e44342934f0c9203941c88193035601b40c780bd0026005400b80e9033a15741ad875b042a03b20cec2e302fe0fd415f418f80da06f493c875b0aba0b8c0c4ce71039e050a0b9c601013102d61c880a701ba08fc0d5814b009e06240c780b506a606ec0fb40b5814e052c0c4818f02e60374067804f03ee0db405a94010da208dc4cf80b08313029c06e823f0356052c067819d0246013c8ea818905fe07dc3ad8630833b148428d932d009a0e020ccc28f0161064e30082ae82fb0f0c73985431fe905060a0837882cf096c3008099122a05e2055c04f04b5029e1c8804f02fa08fc9ce81930156059c12d82850dde10fc02480a703d20a941c4416782fa0832055c17d047e064c4e6939d009e066437b86ff00da01dc0b380a7015606720b3d27902cd06760ee807900260054024804d064e18140bc851b0b2a035403c802b02b606940a8878b0dd106660be823f273a01e4027825b050a10fc0bc804d077e295c015417d8332069c0d58199058205f403c84db009e109c036862500ee087433a88fb0dae195c0ce41ab837a10120d2ce81062a39b20cec0b1075e05520ccc6ab009e151404c860104b505f6355804f02fa06940ce81790b2a069c0cc419d809e))) (q (q (ReplayFast.packedGroup 6 0x1cc019827303ba044c05290b9062e0284046882b0012003442c805b00223efc022802d0256423c38782f1027a077a012d0a702263e3a011c0b70176033c011802500e609cc3268033006242c48568f331ffe041c2f4803903fe0ab47c740398b720c5c3b090ae806b00cc0398273054e07a2012c0250176008c05c80ab21550096012802304de0a5405b80b909b6188c8878f6d01fe041c2f4803903fe02347d68009022200d4062403980020c5418b8fd901be44aa012c023016e02e401283cb0896443a012c295004602ec05c80252155008e05d80b909b6008c01c80f5055a3e4c0fd8f388073008c05b80b90072041c14a8f6c8073188c21384db08b2071401180b70172044414a8fad03f63db2011c4590bce02ec05b807304e600e479d8391004500e6083849f007a10b48bc80028047116421384db0c4606d402681bd004500c61c88601019500be0368031010e0e4403c810f005e022c05981c9037a029c023805d01fa0ec4066876b00ee23dc47c883b0fd620bc078803900e9011e1d780c700a2011a01cc0fb00ba00e2017c39100da00c40fb810f00f200c41df81c9008e00bc07e805d00a30dac077810c805f043c03c8031014e021c07480f1123e222420e83df07ca055402e802f036e0922023c1bd01f20ec402e836b01c20f7448f888901d900c606c8031008e0126059806c808f045c01881cf010606f407b87850186033404380e90206188c037805101a2059402480471c5a0004038911e808f180402380e30335020e0de80a301ed00c608b8115010e073c0e480c3006204742c0839100f2043c066807711ee20ec985808301ed045e05a81cf0185045604381cf0186031c06c40a78722018403c4023814e008a00cc0190045043e0d580228133074c01140078046001c04c4097812e008a021c043004504160828022812b001c04a802281f3001c07c40c5818a008a086c007021d024601180070121023e0118007011d01fe011800700fd015e0038057004501f6003807d004504261ec802280f7008c003807a81ff0cb401140fd800e175a039c00700e6008a033c067004503d626e802281e7131c01140f18672008a077c38d0045031e063802281db269c01140eb8cca008a02cc00700b2008a074c9c90045039e00393c2809b008c003804c808f011c0114037800e00dc01140e38046001c42040338046001c01940e1a49e008a06fc00723a9037635c802281b70b4c01140d785a2008a067c6c90045033632d80228197001c8f580228193001c2e140c3800e08b2060c4df004502f6274802281771b3401140b98d82008a05bc6b7004502d6276802281671894011408b89de008a03bc6d700450186003802300e6075a013c75b01cd008e013802315a9009e106807900ee022c0aa80b300c202d40a98026816b0efc0df81c9039e07dc01840b3810e06fa045c079037e0ebc0308087859e01b2030c20d010e018203bc087037e0b241e0806180ee0522005c00b00c1021e04380db0f9606fc0de8203016603dc04580cb019a0dfc1d8408b800e02d40de808701f206fc06d820309c2122c3e5814f011649e40f3408b915610a42af808b01b102d63e582090b6102ce0e781be8163001c4eb40af845201b2003c007092902b686681490f1a4322054c11702c5029e3558466801f074400740998d560baa04bc6ab0e6d025635580f280ab01540074093830a003a048c6ab028d023e3558144810f042411f408381ae003a03fc6ab0131015e355805680fb1aac0ac407b8d56048203bc7e5047d01ce355817a80cf1aac0fe40618166003a02ec729001d0166355916a809b1aac9a740478d564d5201bc6ab133d00ce3558fde805f18cc0074027a2a208fa011c7e3047d007e0cf800e802b0e54007400b87ea003a003c00b03aa00542e683a9003e001c0c3808700da01dc0b780a90722096c0f7807903ea08dc152815b000201340644007803e002c00b801507520eb42bf823f019e009c1d481d5005e0a4c11b800704b60e442fe815b004500be0f780b1053a17f40fa806d074201dc312800f009a0642013c2ad054207ba00fd39d00da165c2b1800b002a0ea400f80b104b6075414880cf047e18940138267081a3e8a013c0ef0c1610347ab401f8016005c00a83a903aa12642fe806d004e09bc9ce80cf047e189401980ef1f4a3eac00f8f86804f002c00a839100f201b430385fd075207549ce80cf047e18941698216803f00f40cb401583aa4e7406780150b2e08fc036862500ee16b400f876509b2395a00fc765047e01b4312807707ee4f1c14e8036802b00540178027273a0e440058449003e017403c8657047e13d4067859709b60754036862505a61b5c47b89011076227c0de80470386157c1b580eb121a07ac98581e6803f007c39e875c808f01e4101930b06d60402013c0150016033c9ce81d5004e011c13b827d047e01b4075862505a64b540868de2804f00bc28f8521031a0db40fb836b060206ba00ac1d5273a033c2cb800b002e12f42bc802f20061d942478491075a15fc27a87e1002a082c05d873d0eba03aa00ac23f00da18940d680150126009c32a85b2804f1cf43ae80eb008e009c058402f819e047c0ea401581d2019c00f873c8017002c02c807b005e016425684b30722017407181d506f2020c117864d0de6) (ReplayFast.packedGroup 5 0x1cc1bc8155000a001c001803700f2005431583bf007e002c2f94015802601b4003804d005600a4020822306d24b32002c02f00e600140d3837880170c44260400780e6003402680590c9a17dc3b2809700da000c039810f00fe034c027802f01ae3cfc0a4906f1f8a42c404f853522f24fd2001c06d00f20024003802f01ae002c009807307563cf486083af077e000c0028809101e01f4836918106c6171c04f8094802700bc00e400b81ae00bc039810f00121d940d390cc800f0134039810f0012001c02c85f7012e193432387651ee2391c0b8912f211602fc04f9065256a212c8be800b2076034c13e8fdb219a036c9fa400b807608642058ee9016a0464891400781ae06f4004800b002a006c015810f00f20da401783af00460a2c00381e70026068c032820301660212009c073002e02f40608013036a080a00bc1a72171004e039860101ce038c009400780e6002428d8a571fd616540ab8017000e16a404980d50162009a011c02f0b1e01cc32b876b0f1e244c41d80f3261604040d1810a802b01cc1d583d10bca09f410d839c801700dc026810f001201cc00a802f00e6007486683ab1bd24304849875b000a01a483683770015007603981a6802b01ac1a88215003a33740aa800d06f1004606b806c8013043c00483350ec2023c02b800c80130024039810480130024006c02f034d00260048073021e1d843b185ff01c6039400b803727a602449864009821e1d8c3b0800d00f200ac00490c92072014c893400d821e1d8c3b0849700f200ac00490c91dce02bc8934009877e0262002c00500a601b40068009000a0374019807304e6008c311821f0022044c81682a7129100467be82a71eed0036024864d0062001403280dd00e600cc011902d1e22409415381f9066e3f92004c62300e600cc139804a800b01cc13980050066008c0049000800b01cc1398023000a3cd4004c06d01660192002c07304e6188c004800d004200d4002400d801217a4019807304e6188c00b800d002217a431186db05960234470831506120c5c7338ea31d5e04ac1a8867a8023002404e806d006601cc1398623044e23841528e5c801b088c14680630b720654165400980e609cc01980090722023a004c5e9006601cc13980230c46002404e81ff05960c1c059821b03520dbc00683170612411c1a89092801b124c1c78041026a0d72004c07304e6008c00481ed02260e3a004c02300e609cc3268031004a00ec2f480391f2a0c5c050808d1056026c004800d10b200447b9802d081a3e3400a92fb1f1100b6022807304e6077409d8f7f00be0a8c0168f8d02560dcc7c440398076)) (q (ReplayFast.packedGroup 3 0xc004936700c200bc29e80c9019a00041df802b064201b403381a7217a431c84890ab002a3f0a001c079001201cc0268003000e0014301803304fa01ec324800b09b6003c9b3804f0a7a01b40338013064201ac0158853077e0a3409283e28027019c009802b077e12e418984108027019c03680c9060e0db42a38013075e031c2dc84b908220056059832e8027015400f81c71245003e017804f03b21c84015833303e20c8403680d70c4e19b405983af001e0224054400b800a180c0718073009e09f401981d9000e013408780790086039400d802b03e20c84036875b0086035c1d7802100321d7400740058026) (q (ReplayFast.packedGroup 2 0x1840018009000a07cc01583bf000203340038feb0191001e03c800300c200140f9802b077e0004066806d01ae002429180070e424a340ae80eb0bc60e8c1d583d103020a6c04085e4800b00149b38007805e000c03c800900da035c003821702d619b405980b90f1a01940844007805e01840d3400580f2) (ReplayFast.packedGroup 1 0x1b21e1400080a7001900060048079021e000c0008765002202b2000c0a70006000400680aa8003000c000807900c200bc0dc400180f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32028 : (runProg 6 (evenMask 217) (s32028,get4 s32028 0) p32028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h87 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z7428,(R u1 Z3 1)⟩,⟨Z934,Z4743,Z934,Z934⟩,⟨(R u87 Z1615 87),Z5281,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2554 113),Z6570,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z165,Z3614,Z7608,Z165⟩,⟨Z1139,Z4858,Z1139,Z1139⟩,⟨(R Z1885 u108 108),Z5479,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2778,Z6789,Z2778,Z2778⟩⟩,⟨⟨Z365,Z3831,Z7792,Z365⟩,⟨Z1304,Z5022,Z1304,Z1304⟩,⟨(R u112 Z2086 112),Z5748,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2887,(R Z6912 u70 70),Z2887,Z2887⟩⟩,⟨⟨Z565,(R Z4162 u78 78),Z565,Z565⟩,⟨Z1484,(R Z5132 u78 78),Z1484,Z1484⟩,⟨(R u109 Z2326 109),Z6190,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3151 109),Z7086,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,Z7463,(R u65 Z27 65)⟩,⟨Z999,(R Z4764 u78 78),Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5312,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,Z6634,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z206 1),Z3671,Z7658,(R u1 Z206 1)⟩,⟨(R u87 Z1184 87),Z4900,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1959,Z5600,Z1959,Z1959⟩,⟨(R u87 Z2823 87),Z6813,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z404 u80 80),Z3880,Z7841,(R Z404 u80 80)⟩,⟨(R u92 Z1335 92),Z5053,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5859,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,(R Z6959 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u109 Z663 109),Z4212,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1516,(R Z5164 u78 78),Z1516,Z1516⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6322,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3202,Z7146,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7503,(R u1 Z44 1)⟩,⟨(R u87 Z1083 87),(R Z4788 u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1781,(R Z5365 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2682 49),Z6698,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z269,Z3719,Z7680,Z269⟩,⟨Z1201,Z4924,Z1201,Z1201⟩,⟨Z2006,Z5652,Z2006,Z2006⟩,⟨Z2852,Z6851,Z2852,Z2852⟩⟩,⟨⟨Z475,Z4004,Z475,Z475⟩,⟨Z1371,(R (R Z5076 u78 78) u84 84),Z1371,Z1371⟩,⟨(R u43 Z2212 43),Z6010,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3018 43),(R Z6983 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4500,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u32 Z1534 32),(R Z5193 u84 84),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u49 Z2500 49),Z6394,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3259,Z7233,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,Z7558,(R u65 Z118 65)⟩,⟨Z1109,Z4831,Z1109,Z1109⟩,⟨Z1858,Z5435,Z1858,Z1858⟩,⟨Z2751,Z6740,Z2751,Z2751⟩⟩,⟨⟨(R u87 Z340 87),Z3800,Z7775,(R u87 Z340 87)⟩,⟨Z1254,Z4959,Z1254,Z1254⟩,⟨Z2053,Z5689,Z2053,Z2053⟩,⟨Z2871,Z6877,Z2871,Z2871⟩⟩,⟨⟨(R Z510 u78 78),Z4108,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1397,(R Z5098 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2246 43),(R Z6094 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7023 u70 70),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z883,Z4672,Z883,Z883⟩,⟨(R u32 Z1573 32),Z5221,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2522,Z6470,Z2522,Z2522⟩,⟨(R u124 (R u112 Z3302 112) 124),Z7402,(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z7433,(R u1 Z8 1)⟩,⟨(R Z959 u23 23),Z4749,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1621 u96 96),Z5288,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2558 113),Z6582,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,Z3619,Z7629,Z174⟩,⟨(R Z1145 u70 70),Z4876,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1890,Z5486,Z1890,Z1890⟩,⟨Z2783,Z6794,Z2783,Z2783⟩⟩,⟨⟨Z369,Z3849,Z7796,Z369⟩,⟨Z1312,Z5030,Z1312,Z1312⟩,⟨(R u112 Z2090 112),Z5816,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2891,(R Z6934 u70 70),Z2891,Z2891⟩⟩,⟨⟨(R u92 Z594 92),(R Z4173 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1494,(R Z5139 u78 78),Z1494,Z1494⟩,⟨(R u45 Z2334 45),Z6210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3171,Z7107,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,Z7474,(R u65 Z31 65)⟩,⟨Z1008,Z4769,Z1008,Z1008⟩,⟨Z1742,(R Z5319 u84 84),Z1742,Z1742⟩,⟨Z2651,Z6650,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z237 65),Z3677,Z7668,(R u65 Z237 65)⟩,⟨(R u87 Z1188 87),(R Z4906 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1967,Z5625,Z1967,Z1967⟩,⟨Z2834,Z6823,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z434 65),Z3884,Z7847,(R u65 Z434 65)⟩,⟨Z1342,(R Z5060 u78 78),Z1342,Z1342⟩,⟨Z2175,(R Z5954 u70 70),Z2175,Z2175⟩,⟨(R u124 Z2973 124),(R Z6966 u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4240,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u32 Z1520 32),(R Z5170 u78 78),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R (R Z2482 u108 108) u111 111) 112),Z6338,(R u112 (R (R Z2482 u108 108) u111 111) 112),(R u112 (R (R Z2482 u108 108) u111 111) 112)⟩,⟨Z3207,Z7160,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,Z7517,(R u65 Z65 65)⟩,⟨Z1097,Z4800,Z1097,Z1097⟩,⟨(R u43 Z1801 43),(R Z5384 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2712 113),(R Z6713 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z273,Z3737,Z7684,Z273⟩,⟨(R u32 Z1215 32),Z4929,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z5661,Z2018,Z2018⟩,⟨Z2857,Z6855,Z2857,Z2857⟩⟩,⟨⟨Z483,Z4044,Z483,Z483⟩,⟨(R Z1382 u28 28),(R (R Z5081 u78 78) u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2217 43),Z6026,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7003 u70 70),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4524,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1544,(R Z5201 u84 84),Z1544,Z1544⟩,⟨(R u113 Z2508 113),Z6414,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3263 u111 111),Z7246,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,Z7573,(R u65 Z128 65)⟩,⟨Z1113,Z4837,Z1113,Z1113⟩,⟨Z1863,Z5443,Z1863,Z1863⟩,⟨Z2759,Z6755,Z2759,Z2759⟩⟩,⟨⟨Z348,Z3816,Z7779,Z348⟩,⟨Z1267,Z4987,Z1267,Z1267⟩,⟨Z2061,Z5696,Z2061,Z2061⟩,⟨Z2875,Z6883,Z2875,Z2875⟩⟩,⟨⟨(R u43 Z531 43),(R Z4130 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5116 u78 78),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2301 45),Z6118,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R Z7028 u70 70),Z3105,Z3105⟩⟩,⟨⟨Z905,Z4718,Z905,Z905⟩,⟨(R u32 Z1579 32),Z5247,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u49 Z2526 49),Z6486,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,Z7407,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7453,(R u1 Z18 1)⟩,⟨(R u87 Z980 87),(R Z4753 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u32 (R u16 Z1633 16) 32),Z5294,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u49 Z2579 49),Z6590,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3635,Z7639,(R Z188 u84 84)⟩,⟨(R u87 Z1176 87),Z4883,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 Z1925 109),Z5495,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,Z6800,Z2787,Z2787⟩⟩,⟨⟨Z385,Z3868,Z7829,Z385⟩,⟨Z1316,Z5036,Z1316,Z1316⟩,⟨Z2094,Z5833,Z2094,Z2094⟩,⟨(R u113 Z2921 113),(R Z6940 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,(R Z4182 u78 78),Z618,Z618⟩,⟨Z1498,(R Z5144 u78 78),Z1498,Z1498⟩,⟨(R u45 Z2338 45),Z6226,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3180,Z7112,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z7479,(R u1 Z36 1)⟩,⟨(R Z1065 u23 23),Z4775,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1756,(R Z5344 u84 84),Z1756,Z1756⟩,⟨Z2660,Z6670,Z2660,Z2660⟩⟩,⟨⟨Z255,Z3686,Z7672,Z255⟩,⟨(R u87 Z1192 87),(R Z4912 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1981,Z5631,Z1981,Z1981⟩,⟨Z2843,Z6828,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z449 65),Z3976,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1346 92),(R Z5065 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2180,Z5974,Z2180,Z2180⟩,⟨(R u124 Z2984 124),(R Z6973 u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z689,(R Z4256 u84 84),Z689,Z689⟩,⟨Z1525,(R Z5176 u78 78),Z1525,Z1525⟩,⟨(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),Z6358,(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112)⟩,⟨Z3211,Z7191,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z7534,Z88⟩,⟨Z1101,Z4805,Z1101,Z1101⟩,⟨(R u107 Z1819 107),(R Z5397 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2725 113),(R Z6723 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3765,Z7701,(R Z323 u23 23)⟩,⟨(R u32 Z1219 32),Z4935,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2043 u111 111),Z5678,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2863,Z6868,Z2863,Z2863⟩⟩,⟨⟨Z495,(R Z4051 u78 78),Z495,Z495⟩,⟨(R u92 Z1388 92),(R (R Z5087 u78 78) u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2232 107),(R Z6050 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),(R Z7007 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4548,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1563,(R Z5207 u84 84),Z1563,Z1563⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u32 Z3273 32),Z7261,(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨Z153,Z3591,Z7597,Z153⟩,⟨Z1123,Z4842,Z1123,Z1123⟩,⟨Z1869,Z5452,Z1869,Z1869⟩,⟨Z2769,Z6779,Z2769,Z2769⟩⟩,⟨⟨Z356,Z3821,Z7783,Z356⟩,⟨Z1279,Z5000,Z1279,Z1279⟩,⟨Z2072,Z5707,Z2072,Z2072⟩,⟨Z2879,(R Z6892 u70 70),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z547 107),(R Z4142 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,(R Z5121 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2314 109),Z6142,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3134 109),(R Z7036 u70 70),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z926,(R Z4733 u78 78),Z926,Z926⟩,⟨Z1588,Z5252,Z1588,Z1588⟩,⟨(R u49 Z2530 49),Z6506,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3322,Z7414,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z7457,(R u65 Z22 65)⟩,⟨Z992,(R Z4759 u78 78),Z992,Z992⟩,⟨(R u32 (R u16 Z1641 16) 32),Z5301,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2605 113),Z6602,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3652,Z7654,(R Z193 u84 84)⟩,⟨(R u87 Z1180 87),Z4890,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1943,Z5508,Z1943,Z1943⟩,⟨(R Z2809 u23 23),Z6804,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3876,Z7836,(R (R Z400 u70 70) u80 80)⟩,⟨Z1326,Z5043,Z1326,Z1326⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5848,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,(R Z6944 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z638 45),(R Z4188 u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1510,(R Z5158 u78 78),Z1510,Z1510⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6302,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3195,Z7139,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,Z7485,(R u1 Z40 1)⟩,⟨(R u87 Z1071 87),Z4782,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1775,(R Z5355 u84 84),Z1775,Z1775⟩,⟨(R u124 Z2668 124),Z6686,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z262,Z3708,Z7676,Z262⟩,⟨(R u87 Z1197 87),(R Z4917 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1992 u70 70),Z5641,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2847,Z6838,Z2847,Z2847⟩⟩,⟨⟨Z469,Z3984,Z469,Z469⟩,⟨Z1352,(R Z5071 u78 78),Z1352,Z1352⟩,⟨(R Z2203 u108 108),Z5994,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2989,(R Z6978 u70 70),Z2989,Z2989⟩⟩,⟨⟨Z767,Z4464,Z767,Z767⟩,⟨Z1529,(R Z5182 u78 78),Z1529,Z1529⟩,⟨(R u49 Z2493 49),Z6378,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3235,Z7201,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,Z7538,(R u1 Z100 1)⟩,⟨Z1105,Z4812,Z1105,Z1105⟩,⟨Z1849,(R Z5413 u84 84),Z1849,Z1849⟩,⟨Z2742,(R Z6727 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R u87 Z332 87),Z3774,Z7769,(R u87 Z332 87)⟩,⟨(R u87 Z1230 87),(R Z4951 u84 84),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2048 u111 111),Z5683,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2867,Z6872,Z2867,Z2867⟩⟩,⟨⟨(R Z506 u78 78),Z4080,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1392 92),(R Z5093 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2239 107),(R Z6070 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3083 124),(R Z7012 u70 70),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4646,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1569 u78 78) u96 96),Z5214,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2517 113),Z6446,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3295 124),Z7287,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z161,Z3598,Z7601,Z161⟩,⟨Z1130,Z4848,Z1130,Z1130⟩,⟨Z1876,Z5463,Z1876,Z1876⟩,⟨Z2773,Z6785,Z2773,Z2773⟩⟩,⟨⟨Z360,Z3827,Z7788,Z360⟩,⟨Z1296,Z5006,Z1296,Z1296⟩,⟨(R u112 Z2080 112),Z5736,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2883,(R Z6898 u70 70),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z556 107),(R Z4154 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R Z5127 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2322 109),Z6174,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3143 109),Z7073,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z930 u84 84),Z4738,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1611,Z5264,Z1611,Z1611⟩,⟨(R u113 Z2550 113),Z6522,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3326,Z7420,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z7429,(R u1 Z4 1)⟩,⟨Z936,Z4744,Z936,Z936⟩,⟨(R u87 Z1616 87),Z5283,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2555 113),Z6574,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z166,Z3615,Z7617,Z166⟩,⟨(R Z1142 u70 70),Z4868,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1887 u108 108),Z5480,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2779,Z6790,Z2779,Z2779⟩⟩,⟨⟨Z366,Z3842,Z7793,Z366⟩,⟨Z1305,Z5023,Z1305,Z1305⟩,⟨Z2087,Z5749,Z2087,Z2087⟩,⟨Z2888,(R Z6916 u70 70),Z2888,Z2888⟩⟩,⟨⟨(R u16 Z576 16),(R Z4164 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1489,(R Z5134 u78 78),Z1489,Z1489⟩,⟨(R u109 Z2327 109),Z6198,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3153,Z7098,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,Z7464,(R u65 Z28 65)⟩,⟨Z1001,(R Z4766 u78 78),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5314 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,Z6638,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z213 1),Z3672,Z7659,(R u1 Z213 1)⟩,⟨(R u87 Z1185 87),Z4903,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1962,Z5604,Z1962,Z1962⟩,⟨(R u87 Z2828 87),Z6818,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3881,Z7842,(R (R Z405 u70 70) u80 80)⟩,⟨(R u92 Z1336 92),Z5056,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2155,Z5862,Z2155,Z2155⟩,⟨(R Z2968 u60 60),(R Z6962 u70 70),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 Z664 109),Z4224,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1517,(R Z5165 u78 78),Z1517,Z1517⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6326,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3204,Z7147,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,Z7506,(R u1 Z45 1)⟩,⟨Z1093,(R Z4795 u84 84),Z1093,Z1093⟩,⟨Z1782,(R Z5371 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2688 49),Z6702,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z270,Z3722,Z7681,Z270⟩,⟨(R u32 Z1212 32),Z4925,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2012,Z5655,Z2012,Z2012⟩,⟨Z2853,Z6852,Z2853,Z2853⟩⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,⟨Z1372,(R (R Z5077 u78 78) u84 84),Z1372,Z1372⟩,⟨(R u43 Z2213 43),Z6014,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6987 u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z776 u111 111),Z4508,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u32 Z1535 32),(R Z5195 u84 84),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u49 Z2505 49),Z6398,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3260 u111 111),Z7234,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3561,Z7560,(R u65 Z125 65)⟩,⟨Z1110,Z4832,Z1110,Z1110⟩,⟨Z1859,Z5439,Z1859,Z1859⟩,⟨Z2754,Z6742,Z2754,Z2754⟩⟩,⟨⟨Z341,Z3810,Z7776,Z341⟩,⟨Z1255,Z4962,Z1255,Z1255⟩,⟨Z2055,Z5691,Z2055,Z2055⟩,⟨Z2872,Z6878,Z2872,Z2872⟩⟩,⟨⟨(R Z511 u78 78),Z4116,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1400,(R Z5100 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2251 43),Z6102,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7024 u70 70),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z894,Z4680,Z894,Z894⟩,⟨(R u32 Z1575 32),Z5243,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u49 Z2523 49),Z6474,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u112 Z3304 112),Z7403,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,Z7435,(R u1 Z9 1)⟩,⟨Z960,Z4750,Z960,Z960⟩,⟨(R u32 Z1627 32),Z5290,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2574,Z6585,Z2574,Z2574⟩⟩,⟨⟨Z176,Z3620,Z7632,Z176⟩,⟨(R Z1146 u70 70),Z4879,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u45 Z1892 45),Z5487,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2784,Z6795,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z370 16),Z3854,Z7803,(R u16 Z370 16)⟩,⟨Z1313,Z5032,Z1313,Z1313⟩,⟨Z2091,Z5824,Z2091,Z2091⟩,⟨Z2892,(R Z6937 u70 70),Z2892,Z2892⟩⟩,⟨⟨(R u92 Z599 92),(R Z4174 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1495,(R Z5140 u78 78),Z1495,Z1495⟩,⟨(R u45 Z2335 45),Z6214,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3173,Z7109,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7475,(R u65 Z32 65)⟩,⟨Z1042,Z4771,Z1042,Z1042⟩,⟨Z1749,(R Z5325 u84 84),Z1749,Z1749⟩,⟨(R Z2653 u60 60),Z6654,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,Z7669,(R u65 Z239 65)⟩,⟨(R u87 Z1189 87),(R Z4908 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1969,Z5626,Z1969,Z1969⟩,⟨Z2840,Z6824,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z7849,(R u65 Z440 65)⟩,⟨Z1343,(R Z5061 u78 78),Z1343,Z1343⟩,⟨Z2176,Z5958,Z2176,Z2176⟩,⟨(R u124 Z2976 124),(R Z6967 u70 70),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z683 16),Z4246,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1521 32),(R Z5171 u78 78),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),Z6342,(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112)⟩,⟨Z3208,Z7163,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,Z7531,(R u65 Z69 65)⟩,⟨Z1098,Z4801,Z1098,Z1098⟩,⟨(R u43 Z1802 43),(R Z5391 u84 84),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2713 113),(R Z6716 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3739,Z7686,Z300⟩,⟨(R u32 Z1216 32),Z4930,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2020,Z5662,Z2020,Z2020⟩,⟨Z2858,Z6857,Z2858,Z2858⟩⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,⟨(R Z1383 u28 28),(R (R Z5082 u78 78) u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2222 43),(R Z6034 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3037 107),(R Z7004 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4532,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1550,(R Z5202 u84 84),Z1550,Z1550⟩,⟨(R u113 Z2509 113),Z6418,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3264,Z7247,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z7574,(R u65 Z130 65)⟩,⟨Z1114,Z4838,Z1114,Z1114⟩,⟨Z1864,Z5446,Z1864,Z1864⟩,⟨Z2760,Z6758,Z2760,Z2760⟩⟩,⟨⟨Z353,Z3817,Z7780,Z353⟩,⟨Z1275,Z4994,Z1275,Z1275⟩,⟨Z2062,Z5697,Z2062,Z2062⟩,⟨Z2876,(R Z6886 u70 70),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z532 43),(R Z4132 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5118 u78 78),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2306 45),Z6126,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3108 45),(R Z7029 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z906,Z4720,Z906,Z906⟩,⟨(R u32 Z1582 32),Z5249,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 Z2527 49),Z6497,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,Z7408,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7454,(R u65 Z19 65)⟩,⟨(R u87 Z981 87),(R Z4755 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u32 (R u16 Z1635 16) 32),Z5296,(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u49 Z2588 49),Z6594,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3637,Z7641,(R Z190 u84 84)⟩,⟨(R u87 Z1177 87),Z4885,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1931 109),Z5498,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2795,Z6801,Z2795,Z2795⟩⟩,⟨⟨Z386,Z3873,Z7833,Z386⟩,⟨Z1317,Z5038,Z1317,Z1317⟩,⟨(R u112 Z2095 112),Z5837,(R u112 Z2095 112),(R u112 Z2095 112)⟩,⟨(R u113 Z2928 113),(R Z6941 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4183 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1499,(R Z5146 u78 78),Z1499,Z1499⟩,⟨(R u45 Z2339 45),Z6230,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3181,Z7114,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7480,(R u1 Z37 1)⟩,⟨Z1067,Z4776,Z1067,Z1067⟩,⟨Z1768,(R Z5350 u84 84),Z1768,Z1768⟩,⟨(R u124 Z2662 124),Z6674,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z256,Z3690,Z7673,Z256⟩,⟨(R u87 Z1193 87),(R Z4913 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1983,Z5634,Z1983,Z1983⟩,⟨Z2844,Z6830,Z2844,Z2844⟩⟩,⟨⟨Z455,(R Z3978 u78 78),Z455,Z455⟩,⟨(R u92 Z1347 92),(R Z5066 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2199,Z5978,Z2199,Z2199⟩,⟨(R u124 Z2985 124),(R Z6975 u70 70),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z696,(R Z4284 u84 84),Z696,Z696⟩,⟨Z1526,(R Z5177 u78 78),Z1526,Z1526⟩,⟨(R u49 Z2490 49),Z6366,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3220,Z7193,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z7535,(R u1 Z89 1)⟩,⟨Z1102,Z4806,Z1102,Z1102⟩,⟨(R u107 Z1828 107),(R Z5402 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),(R Z6724 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3767,Z7703,(R Z324 u23 23)⟩,⟨Z1220,Z4936,Z1220,Z1220⟩,⟨(R Z2044 u111 111),Z5679,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2864,Z6869,Z2864,Z2864⟩⟩,⟨⟨Z500,(R Z4052 u78 78),Z500,Z500⟩,⟨(R u92 Z1389 92),(R Z5089 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2233 107),(R Z6054 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3079 124),(R Z7008 u70 70),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4552,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1566 u78 78) u96 96),Z5210,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2513 113),Z6434,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u32 Z3279 32),Z7263,(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩,⟨⟨⟨Z158,Z3593,Z7598,Z158⟩,⟨Z1125,Z4843,Z1125,Z1125⟩,⟨Z1870,Z5456,Z1870,Z1870⟩,⟨Z2770,Z6780,Z2770,Z2770⟩⟩,⟨⟨Z357,Z3823,Z7784,Z357⟩,⟨Z1281,Z5001,Z1281,Z1281⟩,⟨(R Z2075 u48 48),Z5724,(R Z2075 u48 48),(R Z2075 u48 48)⟩,⟨Z2880,(R Z6893 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z548 107),(R Z4144 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1467,(R Z5123 u78 78),Z1467,Z1467⟩,⟨(R u109 Z2315 109),Z6150,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3137 109),Z7041,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z927,Z4734,Z927,Z927⟩,⟨Z1591,Z5254,Z1591,Z1591⟩,⟨(R u49 Z2531 49),Z6510,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3323,Z7417,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,Z7458,(R u65 Z23 65)⟩,⟨Z993,(R Z4760 u78 78),Z993,Z993⟩,⟨(R u32 (R u16 Z1645 16) 32),Z5302,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u113 Z2613 113),Z6610,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,Z3653,Z7655,Z194⟩,⟨(R u87 Z1181 87),Z4892,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1947,Z5590,Z1947,Z1947⟩,⟨(R u87 Z2817 87),Z6805,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3877,Z7837,(R (R Z401 u70 70) u80 80)⟩,⟨Z1327,Z5045,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5849,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,(R Z6945 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z657 109),Z4204,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1513,(R Z5159 u78 78),Z1513,Z1513⟩,⟨(R u109 Z2360 109),Z6306,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3197,Z7140,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,Z7488,(R u1 Z41 1)⟩,⟨(R u87 Z1072 87),Z4783,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1778,(R Z5356 u84 84),Z1778,Z1778⟩,⟨(R u124 Z2671 124),Z6690,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z263,Z3710,Z7677,Z263⟩,⟨(R u87 Z1198 87),(R Z4919 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1993 u70 70),Z5642,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2849,Z6848,Z2849,Z2849⟩⟩,⟨⟨Z471,(R Z3986 u84 84),Z471,Z471⟩,⟨Z1353,(R Z5072 u78 78),Z1353,Z1353⟩,⟨(R Z2204 u108 108),Z5998,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z2991,(R Z6979 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4484,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u32 Z1530 32),(R Z5188 u78 78),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2495 49),Z6382,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3236,Z7218,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3555,Z7541,(R u65 Z115 65)⟩,⟨Z1106,Z4826,Z1106,Z1106⟩,⟨Z1850,(R Z5414 u84 84),Z1850,Z1850⟩,⟨Z2748,(R Z6730 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z334 87),Z3793,Z7770,(R u87 Z334 87)⟩,⟨(R u87 Z1231 87),Z4954,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2049,Z5685,Z2049,Z2049⟩,⟨Z2868,Z6873,Z2868,Z2868⟩⟩,⟨⟨(R Z507 u78 78),Z4092,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1393 92),(R Z5094 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2240 107),(R Z6074 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7017 u70 70),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4648,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1570 u78 78),Z5215,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u113 Z2518 113),Z6450,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 (R u112 Z3296 112) 124),Z7292,(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩⟩,⟨⟨⟨Z162,Z3601,Z7602,Z162⟩,⟨Z1132,Z4853,Z1132,Z1132⟩,⟨Z1879,Z5473,Z1879,Z1879⟩,⟨Z2774,Z6786,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z361 16),Z3828,Z7789,(R u16 Z361 16)⟩,⟨Z1299,Z5008,Z1299,Z1299⟩,⟨Z2082,Z5739,Z2082,Z2082⟩,⟨Z2884,(R Z6908 u70 70),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z557 107),(R Z4156 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1478,(R Z5129 u78 78),Z1478,Z1478⟩,⟨(R u109 Z2323 109),Z6178,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3145 109),Z7076,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z931 u84 84),Z4739,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u87 Z1612 87),Z5266,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2551 113),Z6526,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3327,Z7422,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z7430,(R u1 Z5 1)⟩,⟨(R Z957 u23 23),Z4745,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1617,Z5284,Z1617,Z1617⟩,⟨(R u113 Z2556 113),Z6578,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z167,Z3616,Z7619,Z167⟩,⟨Z1143,Z4874,Z1143,Z1143⟩,⟨(R Z1888 u108 108),Z5482,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2781,Z6792,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z367 16),Z3847,Z7794,(R u16 Z367 16)⟩,⟨Z1306,Z5025,Z1306,Z1306⟩,⟨Z2088,Z5752,Z2088,Z2088⟩,⟨Z2889,(R Z6932 u70 70),Z2889,Z2889⟩⟩,⟨⟨(R Z589 u28 28),(R Z4166 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1490,(R Z5136 u78 78),Z1490,Z1490⟩,⟨(R (R u109 Z2328 109) u111 111),Z6202,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3158,Z7101,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,Z7468,(R u65 Z29 65)⟩,⟨Z1002,(R Z4767 u78 78),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5315 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,Z6642,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3674,Z7661,(R u65 Z232 65)⟩,⟨(R u87 Z1186 87),(R Z4904 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1964,Z5606,Z1964,Z1964⟩,⟨(R u87 Z2831 87),Z6820,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z406,Z3882,Z7843,Z406⟩,⟨(R u92 Z1337 92),(R (R Z5057 u78 78) u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2171,Z5871,Z2171,Z2171⟩,⟨(R Z2970 u60 60),(R Z6963 u70 70),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z665 u78 78),Z4228,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1518,(R Z5166 u78 78),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6330,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3205,Z7153,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,Z7507,(R u65 Z63 65)⟩,⟨Z1095,(R Z4797 u84 84),Z1095,Z1095⟩,⟨Z1784,(R Z5372 u84 84),Z1784,Z1784⟩,⟨(R u49 Z2694 49),Z6706,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z271,Z3733,Z7682,Z271⟩,⟨Z1213,Z4926,Z1213,Z1213⟩,⟨Z2015,Z5656,Z2015,Z2015⟩,⟨Z2855,Z6853,Z2855,Z2855⟩⟩,⟨⟨Z480,Z4020,Z480,Z480⟩,⟨Z1373,(R (R Z5079 u78 78) u84 84),Z1373,Z1373⟩,⟨(R u43 Z2214 43),Z6018,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7001 u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4512,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1538,(R Z5196 u84 84),Z1538,Z1538⟩,⟨(R u113 Z2506 113),Z6402,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3261 u111 111),Z7237,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7566,(R u65 Z126 65)⟩,⟨Z1111,Z4834,Z1111,Z1111⟩,⟨Z1860,Z5441,Z1860,Z1860⟩,⟨Z2756,Z6743,Z2756,Z2756⟩⟩,⟨⟨(R u87 Z343 87),Z3811,Z7777,(R u87 Z343 87)⟩,⟨Z1258,Z4964,Z1258,Z1258⟩,⟨Z2056,Z5692,Z2056,Z2056⟩,⟨Z2873,Z6879,Z2873,Z2873⟩⟩,⟨⟨Z512,(R Z4122 u78 78),Z512,Z512⟩,⟨Z1412,(R Z5101 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z6110,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7026 u70 70),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z896,Z4692,Z896,Z896⟩,⟨(R u32 Z1576 32),Z5245,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 (R u112 Z3307 112) 124),Z7405,(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7442,(R u1 Z12 1)⟩,⟨(R Z962 u23 23),(R Z4751 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5291,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨Z2575,Z6586,Z2575,Z2575⟩⟩,⟨⟨Z178,Z3632,Z7634,Z178⟩,⟨(R Z1147 u70 70),Z4881,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u109 Z1918 109),Z5492,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2785,Z6797,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z371 16),Z3861,Z7804,(R u16 Z371 16)⟩,⟨Z1314,Z5034,Z1314,Z1314⟩,⟨(R u112 Z2092 112),Z5826,(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2893,(R Z6938 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u92 Z605 92),(R Z4175 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1496,(R Z5141 u78 78),Z1496,Z1496⟩,⟨(R u45 Z2336 45),Z6218,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3176,Z7110,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7476,(R u65 Z34 65)⟩,⟨(R Z1063 u23 23),Z4772,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1754,(R Z5326 u84 84),Z1754,Z1754⟩,⟨(R Z2654 u60 60),Z6658,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z244 u70 70),Z3682,Z7670,(R Z244 u70 70)⟩,⟨(R u87 Z1190 87),(R Z4909 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1972,Z5628,Z1972,Z1972⟩,⟨Z2841,Z6825,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z443 65),Z3886,Z7850,(R u65 Z443 65)⟩,⟨(R u92 Z1344 92),(R Z5062 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2177,Z5962,Z2177,Z2177⟩,⟨Z2978,(R Z6968 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z685 16),Z4248,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u32 Z1522 32),(R Z5172 u78 78),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),Z6346,(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112)⟩,⟨Z3209,Z7167,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,Z7532,(R u65 Z70 65)⟩,⟨Z1099,Z4802,Z1099,Z1099⟩,⟨(R u107 Z1815 107),(R Z5393 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2714 113),(R Z6719 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z309,Z3756,Z7687,Z309⟩,⟨Z1217,Z4931,Z1217,Z1217⟩,⟨Z2021,Z5672,Z2021,Z2021⟩,⟨Z2859,Z6858,Z2859,Z2859⟩⟩,⟨⟨Z485,(R Z4049 u78 78),Z485,Z485⟩,⟨(R Z1385 u28 28),(R (R Z5084 u78 78) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2224 43),(R Z6042 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3041 107),(R Z7005 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4540,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1552,(R Z5204 u84 84),Z1552,Z1552⟩,⟨(R u113 Z2510 113),Z6422,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3266,Z7258,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z7576,Z141⟩,⟨Z1115,Z4840,Z1115,Z1115⟩,⟨Z1866,Z5447,Z1866,Z1866⟩,⟨Z2762,Z6760,Z2762,Z2762⟩⟩,⟨⟨Z354,Z3818,Z7781,Z354⟩,⟨Z1276,Z4995,Z1276,Z1276⟩,⟨Z2065,Z5703,Z2065,Z2065⟩,⟨Z2877,(R Z6888 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z542 107),(R Z4138 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5119 u78 78),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2309 45),Z6134,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3115 45),(R Z7031 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z907,Z4730,Z907,Z907⟩,⟨Z1584,Z5250,Z1584,Z1584⟩,⟨(R u49 Z2528 49),Z6498,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,Z7410,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7455,(R u65 Z20 65)⟩,⟨(R Z986 u84 84),(R Z4756 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u32 (R u16 Z1639 16) 32),Z5297,(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2602 113),Z6597,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3639,Z7652,(R Z191 u84 84)⟩,⟨(R u87 Z1178 87),Z4887,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1936 109),Z5504,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2801,Z6802,Z2801,Z2801⟩⟩,⟨⟨Z389,Z3874,Z7834,Z389⟩,⟨Z1324,Z5040,Z1324,Z1324⟩,⟨Z2098,Z5841,Z2098,Z2098⟩,⟨(R u113 Z2934 113),(R Z6942 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4184 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1503,(R Z5147 u78 78),Z1503,Z1503⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6294,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3182,Z7116,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,Z7482,(R u1 Z38 1)⟩,⟨(R Z1068 u23 23),Z4778,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1770,(R Z5351 u84 84),Z1770,Z1770⟩,⟨(R u124 Z2665 124),Z6678,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z257,Z3694,Z7674,Z257⟩,⟨(R u87 Z1194 87),(R Z4914 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1986,Z5636,Z1986,Z1986⟩,⟨Z2845,Z6833,Z2845,Z2845⟩⟩,⟨⟨Z459,(R Z3979 u78 78),Z459,Z459⟩,⟨(R u92 Z1348 92),(R Z5067 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2201,Z5982,Z2201,Z2201⟩,⟨(R u124 Z2987 124),(R Z6976 u70 70),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z724,(R Z4312 u84 84),Z724,Z724⟩,⟨Z1527,(R Z5179 u78 78),Z1527,Z1527⟩,⟨(R u49 Z2491 49),Z6370,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3232,Z7197,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,Z7536,(R u1 Z91 1)⟩,⟨Z1103,Z4809,Z1103,Z1103⟩,⟨Z1833,(R Z5404 u84 84),Z1833,Z1833⟩,⟨Z2731,(R Z6725 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z328,Z3769,Z7704,Z328⟩,⟨(R u32 Z1221 32),(R Z4937 u84 84),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2046 u111 111),Z5680,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2865,Z6870,Z2865,Z2865⟩⟩,⟨⟨Z501,Z4056,Z501,Z501⟩,⟨(R u92 Z1390 92),(R Z5090 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2234 107),(R Z6058 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3080 124),(R Z7010 u70 70),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4636,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1567 u96 96),Z5211,(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u113 Z2515 113),Z6438,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3291 124),Z7264,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨Z159,Z3595,Z7599,Z159⟩,⟨Z1126,Z4845,Z1126,Z1126⟩,⟨Z1873,Z5460,Z1873,Z1873⟩,⟨Z2771,Z6781,Z2771,Z2771⟩⟩,⟨⟨(R u16 Z358 16),Z3825,Z7786,(R u16 Z358 16)⟩,⟨Z1286,Z5004,Z1286,Z1286⟩,⟨(R u112 Z2077 112),Z5731,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2881,(R Z6895 u70 70),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z551 107),(R Z4146 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,(R Z5125 u78 78),Z1468,Z1468⟩,⟨(R u109 Z2316 109),Z6158,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3139 109),Z7047,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z928,(R Z4735 u84 84),Z928,Z928⟩,⟨(R u87 Z1609 87),Z5256,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2532 49),Z6514,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3324,Z7418,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,Z7459,(R u65 Z25 65)⟩,⟨Z995,(R Z4761 u78 78),Z995,Z995⟩,⟨(R u32 (R Z1647 u28 28) 32),Z5308,(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u113 Z2614 113),Z6622,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3654,Z7656,(R u1 Z195 1)⟩,⟨(R u87 Z1182 87),Z4893,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1955,Z5591,Z1955,Z1955⟩,⟨(R u87 Z2820 87),Z6809,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z402 u70 70),Z3878,Z7838,(R Z402 u70 70)⟩,⟨(R Z1328 u28 28),Z5046,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5852,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2952,(R Z6950 u70 70),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z659 109),Z4206,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1514,(R Z5161 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2361 109),Z6314,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3198,Z7141,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,Z7492,(R u1 Z42 1)⟩,⟨Z1076,(R Z4784 u84 84),Z1076,Z1076⟩,⟨Z1779,(R Z5359 u84 84),Z1779,Z1779⟩,⟨(R Z2677 u84 84),Z6694,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z267,Z3712,Z7678,Z267⟩,⟨(R u87 Z1199 87),(R Z4920 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z1994 u70 70),Z5648,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2850,Z6849,Z2850,Z2850⟩⟩,⟨⟨Z472,Z4000,Z472,Z472⟩,⟨Z1358,(R (R Z5073 u78 78) u84 84),Z1358,Z1358⟩,⟨(R Z2205 u108 108),Z6002,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2997,(R Z6980 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4488,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u32 Z1531 32),(R Z5189 u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2497 49),Z6386,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3246,Z7229,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,Z7552,(R u65 Z116 65)⟩,⟨Z1107,Z4829,Z1107,Z1107⟩,⟨Z1853,(R Z5417 u84 84),Z1853,Z1853⟩,⟨Z2749,Z6736,Z2749,Z2749⟩⟩,⟨⟨Z335,Z3794,Z7771,Z335⟩,⟨(R u87 Z1237 87),Z4957,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2050,Z5686,Z2050,Z2050⟩,⟨Z2869,Z6875,Z2869,Z2869⟩⟩,⟨⟨(R Z508 u78 78),Z4096,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1394 92),(R Z5095 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z6086 u70 70),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7021 u70 70),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5218,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2519 113),Z6458,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u112 Z3298 112),Z7398,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨Z163,Z3602,Z7603,Z163⟩,⟨Z1134,Z4855,Z1134,Z1134⟩,⟨Z1882,Z5474,Z1882,Z1882⟩,⟨Z2775,Z6787,Z2775,Z2775⟩⟩,⟨⟨Z363,Z3829,Z7790,Z363⟩,⟨Z1301,Z5010,Z1301,Z1301⟩,⟨(R u112 Z2083 112),Z5741,(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨Z2885,(R Z6910 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z558 107),(R Z4158 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1479,(R Z5130 u78 78),Z1479,Z1479⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3147 109),Z7079,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z932 u84 84),Z4740,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u87 Z1613 87),Z5267,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2552 113),Z6530,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3328,Z7425,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z7432,(R u1 Z7 1)⟩,⟨(R Z958 u23 23),Z4747,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1618 87),Z5286,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2557 113),Z6581,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z172,Z3617,Z7623,Z172⟩,⟨(R Z1144 u70 70),Z4875,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1889 u108 108),Z5484,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2782,Z6793,Z2782,Z2782⟩⟩,⟨⟨(R u16 Z368 16),Z3848,Z7795,(R u16 Z368 16)⟩,⟨Z1307,Z5027,Z1307,Z1307⟩,⟨(R u112 Z2089 112),Z5812,(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2890,(R Z6933 u70 70),Z2890,Z2890⟩⟩,⟨⟨Z593,(R Z4168 u78 78),Z593,Z593⟩,⟨Z1493,(R Z5137 u78 78),Z1493,Z1493⟩,⟨Z2329,Z6206,Z2329,Z2329⟩,⟨Z3169,Z7102,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z7473,(R u65 Z30 65)⟩,⟨Z1005,(R Z4768 u84 84),Z1005,Z1005⟩,⟨Z1731,(R Z5316 u84 84),Z1731,Z1731⟩,⟨(R Z2650 u60 60),Z6646,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,Z7667,(R u65 Z233 65)⟩,⟨(R u87 Z1187 87),(R (R Z4905 u78 78) u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1965,Z5607,Z1965,Z1965⟩,⟨(R u87 Z2833 87),Z6822,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,Z7845,(R u1 Z414 1)⟩,⟨Z1341,(R Z5058 u78 78),Z1341,Z1341⟩,⟨Z2174,Z5895,Z2174,Z2174⟩,⟨Z2971,(R Z6965 u70 70),Z2971,Z2971⟩⟩,⟨⟨Z679,Z4232,Z679,Z679⟩,⟨Z1519,(R Z5168 u78 78),Z1519,Z1519⟩,⟨(R u112 Z2475 112),Z6334,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3206,Z7158,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,Z7510,(R u65 Z64 65)⟩,⟨Z1096,(R Z4798 u84 84),Z1096,Z1096⟩,⟨(R u43 Z1789 43),(R Z5382 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2708 113),Z6710,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z272,Z3735,Z7683,Z272⟩,⟨Z1214,Z4928,Z1214,Z1214⟩,⟨Z2017,Z5659,Z2017,Z2017⟩,⟨Z2856,Z6854,Z2856,Z2856⟩⟩,⟨⟨Z481,Z4036,Z481,Z481⟩,⟨(R Z1381 u28 28),(R (R Z5080 u78 78) u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2216 43),Z6022,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7002 u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4520,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1539,(R Z5200 u84 84),Z1539,Z1539⟩,⟨(R u113 Z2507 113),Z6406,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3262 u111 111),Z7239,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z7569,(R u65 Z127 65)⟩,⟨Z1112,Z4836,Z1112,Z1112⟩,⟨Z1862,Z5442,Z1862,Z1862⟩,⟨Z2757,Z6752,Z2757,Z2757⟩⟩,⟨⟨(R u87 Z346 87),Z3813,Z7778,(R u87 Z346 87)⟩,⟨Z1266,Z4965,Z1266,Z1266⟩,⟨Z2059,Z5694,Z2059,Z2059⟩,⟨Z2874,Z6880,Z2874,Z2874⟩⟩,⟨⟨(R u43 Z522 43),(R Z4124 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1442 92),(R Z5115 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2300 45),Z6114,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7027 u70 70),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z904,Z4716,Z904,Z904⟩,⟨(R u32 Z1578 32),Z5246,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2525 49),Z6482,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,Z7406,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,Z7443,(R u1 Z16 1)⟩,⟨(R u87 Z979 87),(R (R Z4752 u78 78) u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u32 Z1629 32),Z5292,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2576 49),Z6587,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,Z3633,Z7637,Z185⟩,⟨(R u87 Z1175 87),Z4882,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1924 109),Z5493,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2786,Z6798,Z2786,Z2786⟩⟩,⟨⟨Z372,Z3866,Z7827,Z372⟩,⟨Z1315,Z5035,Z1315,Z1315⟩,⟨(R u112 Z2093 112),Z5827,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u49 Z2902 49),(R Z6939 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4176 u78 78),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1497,(R Z5142 u78 78),Z1497,Z1497⟩,⟨(R u45 Z2337 45),Z6222,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3179,Z7111,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7478,Z35⟩,⟨(R Z1064 u23 23),Z4773,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1755,(R Z5341 u84 84),Z1755,Z1755⟩,⟨(R u124 Z2659 124),Z6666,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z251,Z3684,Z7671,Z251⟩,⟨(R u87 Z1191 87),(R Z4910 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1975,Z5630,Z1975,Z1975⟩,⟨Z2842,Z6827,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z446 65),Z3974,Z7852,(R u65 Z446 65)⟩,⟨(R u92 Z1345 92),(R Z5064 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2178,Z5970,Z2178,Z2178⟩,⟨(R u124 Z2983 124),(R Z6970 u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z688,Z4252,Z688,Z688⟩,⟨(R u32 Z1523 32),(R Z5174 u78 78),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z6350,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,⟨Z3210,Z7189,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,Z7533,(R u65 Z71 65)⟩,⟨Z1100,Z4804,Z1100,Z1100⟩,⟨(R u107 Z1818 107),(R Z5396 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2720 113),(R Z6722 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3763,Z7700,(R Z321 u23 23)⟩,⟨(R u32 Z1218 32),Z4933,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2041,Z5676,Z2041,Z2041⟩,⟨Z2861,Z6863,Z2861,Z2861⟩⟩,⟨⟨Z489,(R Z4050 u78 78),Z489,Z489⟩,⟨(R u92 Z1387 92),(R (R Z5086 u78 78) u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2225 43),(R Z6046 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3042 107),(R Z7006 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4546,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1554,(R Z5206 u84 84),Z1554,Z1554⟩,⟨(R u113 Z2511 113),Z6426,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u32 Z3268 32),Z7260,(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨Z151,Z3589,Z7577,Z151⟩,⟨Z1122,Z4841,Z1122,Z1122⟩,⟨Z1867,Z5450,Z1867,Z1867⟩,⟨Z2764,Z6763,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z355 16),Z3820,Z7782,(R u16 Z355 16)⟩,⟨Z1278,Z4998,Z1278,Z1278⟩,⟨Z2068,Z5704,Z2068,Z2068⟩,⟨Z2878,(R Z6889 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z545 107),(R Z4140 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5120 u78 78),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 Z2312 45),Z6138,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3121 45),(R Z7033 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z908,Z4732,Z908,Z908⟩,⟨Z1585,Z5251,Z1585,Z1585⟩,⟨(R u49 Z2529 49),Z6502,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,Z7411,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z7456,(R u65 Z21 65)⟩,⟨Z990,(R Z4757 u78 78),Z990,Z990⟩,⟨(R u32 Z1640 32),Z5299,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2603 113),Z6598,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3641,Z7653,(R Z192 u84 84)⟩,⟨(R u87 Z1179 87),Z4888,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1939,Z5505,Z1939,Z1939⟩,⟨Z2804,Z6803,Z2804,Z2804⟩⟩,⟨⟨Z398,Z3875,Z7835,Z398⟩,⟨Z1325,Z5041,Z1325,Z1325⟩,⟨Z2102,Z5842,Z2102,Z2102⟩,⟨(R u113 Z2937 113),(R Z6943 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4186 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1509,(R Z5157 u78 78),Z1509,Z1509⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6298,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3184,Z7138,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7483,(R u1 Z39 1)⟩,⟨(R u87 Z1070 87),Z4780,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1771,(R Z5352 u84 84),Z1771,Z1771⟩,⟨Z2666,Z6682,Z2666,Z2666⟩⟩,⟨⟨Z261,Z3707,Z7675,Z261⟩,⟨(R u87 Z1196 87),(R Z4915 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1991 u70 70),Z5639,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2846,Z6834,Z2846,Z2846⟩⟩,⟨⟨Z466,(R Z3980 u78 78),Z466,Z466⟩,⟨Z1351,(R Z5069 u78 78),Z1351,Z1351⟩,⟨(R Z2202 u108 108),Z5986,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u124 Z2988 124),(R Z6977 u70 70),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z732 16),Z4444,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1528,(R Z5181 u78 78),Z1528,Z1528⟩,⟨(R u49 Z2492 49),Z6374,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3234,Z7200,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3551,Z7537,(R u1 Z99 1)⟩,⟨Z1104,Z4811,Z1104,Z1104⟩,⟨Z1837,(R Z5407 u84 84),Z1837,Z1837⟩,⟨Z2734,(R Z6726 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z331,Z3773,Z7732,Z331⟩,⟨(R Z1224 u23 23),(R Z4944 u84 84),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R Z2047 u111 111),Z5681,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2866,Z6871,Z2866,Z2866⟩⟩,⟨⟨Z505,Z4076,Z505,Z505⟩,⟨(R u92 Z1391 92),(R Z5091 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2238 107),(R Z6066 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7011 u70 70),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4644,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1568 u78 78) u96 96),Z5213,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u112 Z3293 112),Z7277,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨Z160,Z3596,Z7600,Z160⟩,⟨Z1128,Z4847,Z1128,Z1128⟩,⟨Z1875,Z5462,Z1875,Z1875⟩,⟨Z2772,Z6784,Z2772,Z2772⟩⟩,⟨⟨Z359,Z3826,Z7787,Z359⟩,⟨Z1287,Z5005,Z1287,Z1287⟩,⟨Z2079,Z5732,Z2079,Z2079⟩,⟨Z2882,(R Z6896 u70 70),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z554 107),(R Z4148 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,(R Z5126 u78 78),Z1471,Z1471⟩,⟨(R u109 Z2317 109),Z6162,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3141 109),Z7068,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z929,Z4736,Z929,Z929⟩,⟨Z1610,Z5257,Z1610,Z1610⟩,⟨(R u113 Z2549 113),Z6518,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,Z7419,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,Z7460,(R u65 Z26 65)⟩,⟨Z996,(R Z4762 u78 78),Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5309,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),Z6630,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3658,Z7657,(R u1 Z200 1)⟩,⟨(R u87 Z1183 87),Z4899,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1956,Z5594,Z1956,Z1956⟩,⟨(R u87 Z2822 87),Z6812,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3879,Z7839,(R (R Z403 u70 70) u80 80)⟩,⟨(R u92 Z1334 92),Z5052,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5858,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2963,(R Z6954 u70 70),Z2963,Z2963⟩⟩,⟨⟨(R u109 Z660 109),Z4208,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1515,(R Z5163 u78 78),Z1515,Z1515⟩,⟨(R u109 Z2363 109),Z6318,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3199,Z7144,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7496,(R u1 Z43 1)⟩,⟨(R u87 Z1082 87),(R Z4786 u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1780,(R Z5362 u84 84),Z1780,Z1780⟩,⟨Z2681,Z6697,Z2681,Z2681⟩⟩,⟨⟨Z268,Z3713,Z7679,Z268⟩,⟨(R u87 Z1200 87),Z4922,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z1995 u70 70),Z5649,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2851,Z6850,Z2851,Z2851⟩⟩,⟨⟨Z474,Z4002,Z474,Z474⟩,⟨Z1360,(R (R Z5075 u78 78) u84 84),Z1360,Z1360⟩,⟨Z2206,Z6006,Z2206,Z2206⟩,⟨Z2999,(R Z6981 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4498,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u32 Z1532 32),(R Z5192 u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u49 Z2499 49),Z6390,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3258 u111 111),Z7232,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,Z7556,(R u65 Z117 65)⟩,⟨Z1108,Z4830,Z1108,Z1108⟩,⟨Z1856,Z5432,Z1856,Z1856⟩,⟨Z2750,Z6739,Z2750,Z2750⟩⟩,⟨⟨(R u87 Z336 87),Z3799,Z7772,(R u87 Z336 87)⟩,⟨(R (R Z1253 u84 84) u96 96),Z4958,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2052,Z5687,Z2052,Z2052⟩,⟨Z2870,Z6876,Z2870,Z2870⟩⟩,⟨⟨Z509,Z4100,Z509,Z509⟩,⟨(R u92 Z1395 92),(R Z5096 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2244 43),(R Z6090 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3089 124),(R Z7022 u70 70),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4668,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1572,Z5220,Z1572,Z1572⟩,⟨(R u113 Z2521 113),Z6466,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3301 124),Z7399,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨Z164,Z3613,Z7604,Z164⟩,⟨Z1136,Z4857,Z1136,Z1136⟩,⟨(R Z1884 u108 108),Z5477,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2776,Z6788,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z364 16),Z3830,Z7791,(R u16 Z364 16)⟩,⟨Z1302,Z5011,Z1302,Z1302⟩,⟨(R u112 Z2084 112),Z5742,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2886,(R Z6911 u70 70),Z2886,Z2886⟩⟩,⟨⟨Z559,(R Z4160 u78 78),Z559,Z559⟩,⟨Z1483,(R Z5131 u78 78),Z1483,Z1483⟩,⟨(R u109 Z2325 109),Z6186,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3150 109),Z7083,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z933 u84 84),Z4742,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1614,Z5279,Z1614,Z1614⟩,⟨(R u113 Z2553 113),Z6569,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3337,Z7427,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32028 ok32028)
