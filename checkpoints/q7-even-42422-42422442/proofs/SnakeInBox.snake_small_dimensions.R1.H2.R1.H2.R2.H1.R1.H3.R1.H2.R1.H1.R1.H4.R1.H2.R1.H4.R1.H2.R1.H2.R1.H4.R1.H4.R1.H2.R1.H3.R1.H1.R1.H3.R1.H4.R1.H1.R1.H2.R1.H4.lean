import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s23301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087801516) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 123157383315552) (lf 22542605918217) (lf 22542605918217)) (node (lf 1990867) (lf 1153052357497307172) (lf 1990867) (lf 1990867)) (lf 2023667)) (node (node (lf 6198790635083801870468) (lf 138552291123278) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1089970077883973778) (lf 1080969475899916342) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1663131) (lf 141303419248833)) (node (node (lf 114909770817679) (lf 9371954874934276915216) (lf 114909770817679) (lf 114909770817679)) (node (lf 117111478853765) (lf 122606285062156) (lf 117111478853765) (lf 117111478853765)) (lf 7315693637) (lf 3457353)) (node (node (lf 10671579275) (lf 1144013272002838558) (lf 10671579275) (lf 10671579275)) (node (lf 8707854109071898132676) (lf 1152999579327774732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127393965) (lf 878285499884830736))) (node (node (node (lf 1335443) (lf 13087801524) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 123158188621920) (lf 11611234443) (lf 11611234443)) (node (lf 974931) (lf 1153052360450097232) (lf 974931) (lf 974931)) (lf 135256306680024)) (node (node (lf 1140957195) (lf 5829855753602429288464) (lf 1140957195) (lf 1140957195)) (node (lf 65424767508519) (lf 954873085050912840) (lf 65424767508519) (lf 65424767508519)) (lf 794719) (lf 3293453)) (node (node (lf 99516071190675) (lf 927836091439497240) (lf 99516071190675) (lf 99516071190675)) (node (lf 8486430125394151096454) (lf 1071979317867429924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047274535) (lf 3359063)) (node (node (lf 8191210140077751713934) (lf 1135017067863932958) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8781650092016033906830) (lf 1153012774004375572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114718443) (lf 138551552507920))) (node (node (node (lf 11074117765) (lf 1144021519950659638) (lf 11074117765) (lf 11074117765)) (node (lf 1368207) (lf 138552290934862) (lf 1368207) (lf 1368207)) (lf 1777753) (lf 1153060609606975708)) (node (node (lf 43432789794823) (lf 98967590404112) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564735) (lf 1080980471687282772) (lf 1564735) (lf 1564735)) (lf 141302345474209) (lf 3391773)) (node (node (lf 3691192343) (lf 954868684320047128) (lf 3691192343) (lf 3691192343)) (node (lf 128107132035269) (lf 1071984269629177960) (lf 128107132035269) (lf 128107132035269)) (lf 15638257833) (lf 3162467)) (node (node (lf 303139) (lf 900814494748966952) (lf 303139) (lf 303139)) (node (lf 53331750395921) (lf 1044926383753330726) (lf 53331750395921) (lf 53331750395921)) (lf 16175177961) (lf 138551552573464))) (node (node (node (lf 13745036271623) (lf 918844288233209928) (lf 13745036271623) (lf 13745036271623)) (node (lf 1581201) (lf 1144014372990861366) (lf 1581201) (lf 1581201)) (lf 1777817) (lf 17249067261)) (node (node (lf 13892706439) (lf 8855256889685120040976) (lf 13892706439) (lf 13892706439)) (node (lf 12953575585) (lf 8855392031758801862734) (lf 12953575585) (lf 12953575585)) (lf 1990885) (lf 3162411)) (node (node (lf 10330573028832560988180) (lf 105564660285470) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15772262603) (lf 1153012773199069192) (lf 15772262603) (lf 15772262603)) (lf 15906726059) (lf 3178869)) (node (node (lf 8412526040113757855906) (lf 900825489865244712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724066449) (lf 140750643003460) (lf 114912724066449) (lf 114912724066449)) (lf 139104664576213) (lf 138549405138974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561320181844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 105565331488822) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726248130400632900) (lf 1153029268155433002) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783987)) (node (node (lf 7379454317793767399558) (lf 1080980471888609364) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 134702322573461) (lf 8855355989767643299894) (lf 134702322573461) (lf 134702322573461)) (lf 6510321749) (lf 3219847)) (node (node (lf 14026940553) (lf 864778000074522648) (lf 14026940553) (lf 14026940553)) (node (lf 7822338331541218279556) (lf 140752454795278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6778560549) (lf 3391821)) (node (node (lf 1302559) (lf 8264961087021922041886) (lf 1302559) (lf 1302559)) (node (lf 8707854107422429315212) (lf 936836692819181580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999) (lf 98966986424336))) (node (node (node (lf 2483101701) (lf 123158390014048) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 918844286689706056) (lf 11611234445) (lf 11611234445)) (lf 974871) (lf 1040507)) (node (node (lf 95117487743115) (lf 9371630615761105649680) (lf 95117487743115) (lf 95117487743115)) (node (lf 1107989974220161174) (lf 1144024269400817736) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1843423) (lf 3375377)) (node (node (lf 117108257235077) (lf 138550009069592) (lf 117108257235077) (lf 117108257235077)) (node (lf 40136939708425) (lf 140752454991910) (lf 40136939708425) (lf 40136939708425)) (lf 15638257863) (lf 3391835)) (node (node (lf 106113677910161) (lf 1135020366398865438) (lf 106113677910161) (lf 106113677910161)) (node (lf 62127843434573) (lf 1153035863748902932) (lf 62127843434573) (lf 62127843434573)) (lf 16040911055) (lf 94568939978776))) (node (node (node (lf 13221798021) (lf 113262583898190) (lf 13221798021) (lf 13221798021)) (node (lf 1958031) (lf 138552693588052) (lf 1958031) (lf 1958031)) (lf 6510288969) (lf 2089087)) (node (node (lf 87420906365067) (lf 918828891647868944) (lf 87420906365067) (lf 87420906365067)) (node (lf 69823216672799) (lf 138553499058272) (lf 69823216672799) (lf 69823216672799)) (lf 8302034753247350751392) (lf 3359007)) (node (node (lf 10268893319) (lf 1144019868669952024) (lf 10268893319) (lf 10268893319)) (node (lf 128106595131529) (lf 1152998479547695112) (lf 128106595131529) (lf 128106595131529)) (lf 16175145161) (lf 3178861)) (node (node (lf 1351843) (lf 1080958479844114472) (lf 1351843) (lf 1351843)) (node (lf 62127843385361) (lf 936842191719497770) (lf 62127843385361) (lf 62127843385361)) (lf 9445818464107210014928) (lf 98966986539038))) (node (node (node (lf 40134926082057) (lf 1080973874818842696) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611218065) (lf 116561118920788) (lf 11611218065) (lf 11611218065)) (lf 1007691) (lf 17249067201)) (node (node (lf 9346855575561) (lf 927847086018904080) (lf 9346855575561) (lf 9346855575561)) (node (lf 565315) (lf 1135030265627541588) (lf 565315) (lf 565315)) (lf 1892547) (lf 3178809)) (node (node (lf 84122774184073) (lf 954857689606422558) (lf 84122774184073) (lf 84122774184073)) (node (lf 1679437) (lf 936823494652919816) (lf 1679437) (lf 1679437)) (lf 1941613) (lf 3252619)) (node (node (lf 10846928731713944436742) (lf 1008911880922333224) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 123709085524113) (lf 1098992669026058320) (lf 123709085524113) (lf 123709085524113)) (lf 16980549845) (lf 94569275613224)))) (node (node (node (node (lf 1335429) (lf 131954482970736) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 954863188104085558) (lf 11342766245) (lf 11342766245)) (node (lf 9003002018649834406084) (lf 1153035865762168882) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781943)) (node (node (lf 5033271307) (lf 1080987068958376032) (lf 5033271307) (lf 5033271307)) (node (lf 134152566751380) (lf 8855392018564662329398) (lf 134152566751380) (lf 134152566751380)) (lf 761941) (lf 3293443)) (node (node (lf 10134659219) (lf 1134993977716752408) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 122606956314666) (lf 1630279) (lf 1630279)) (lf 15638241445) (lf 3440975)) (node (node (lf 10551960982613777367054) (lf 900825489194156062) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100948774286038799349235726) (lf 7674701295563557027852) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203907735787) (lf 105564056190992))) (node (node (node (lf 2483200005) (lf 107215270101046) (lf 2483200005) (lf 2483200005)) (node (lf 15906218125) (lf 1144024268058640456) (lf 15906218125) (lf 15906218125)) (lf 1777815) (lf 17114816755)) (node (node (lf 112711552868493) (lf 864777999537651728) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772715033) (lf 1080976073640771660) (lf 31339772715033) (lf 31339772715033)) (lf 1843297) (lf 3358995)) (node (node (lf 954846693886673028) (lf 954862087250280472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99135754527527676485877828) (lf 1071979318270083114) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577781927) (lf 3318163)) (node (node (lf 123705863905425) (lf 9371900839435329765406) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535523123217) (lf 747687708834709540) (lf 44535523123217) (lf 44535523123217)) (lf 62129856946281) (lf 107215269855256))) (node (node (node (lf 2617368583) (lf 123158188548192) (lf 2617368583) (lf 2617368583)) (node (lf 16040583311) (lf 1144037462198173792) (lf 16040583311) (lf 16040583311)) (lf 14564368585) (lf 14093884496544365527102)) (node (node (lf 10671497359) (lf 1080958478233501712) (lf 10671497359) (lf 10671497359)) (node (lf 12953575583) (lf 139654889734270) (lf 12953575583) (lf 12953575583)) (lf 843877) (lf 3490079)) (node (node (lf 10671546503) (lf 9371900836136794882072) (lf 10671546503) (lf 10671546503)) (node (lf 8560262138234951729288) (lf 7674512142180183867400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8855486620552901755048) (lf 3342701)) (node (node (lf 1315106069458231330) (lf 105565197238312) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 132505178595533) (lf 140749435043890) (lf 132505178595533) (lf 132505178595533)) (lf 16443662515) (lf 900827138461597726))) (node (node (node (lf 110511187370119) (lf 954875282128011340) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174817449) (lf 139650863104126) (lf 16174817449) (lf 16174817449)) (lf 1810635) (lf 17249050849)) (node (node (lf 1224988445433233416) (lf 138551351181328) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1663171) (lf 1144052858045317204) (lf 1663171) (lf 1663171)) (lf 1925283) (lf 3178821)) (node (node (lf 119307817394313) (lf 1144008873956327454) (lf 119307817394313) (lf 119307817394313)) (node (lf 100344827939109294114947140) (lf 1153029265873731592) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639725) (lf 3416479)) (node (node (lf 10847144912192639614982) (lf 1135023665604886568) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8855378520966094717072) (lf 140753864228980) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 139104664461525) (lf 900827139132686376)))) (node (node (node (node (lf 1335431) (lf 139649520787582) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 109964049088584) (lf 15637749925) (lf 15637749925)) (node (lf 729159) (lf 1153035866567475262) (lf 729159) (lf 729159)) (lf 17248887001)) (node (node (lf 13624254603) (lf 1144046259834699888) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930803) (lf 9371954895824997842998) (lf 34638441930803) (lf 34638441930803)) (lf 16980386013) (lf 3547567)) (node (node (lf 12013756563) (lf 819749700382408728) (lf 12013756563) (lf 12013756563)) (node (lf 13490512007) (lf 122609506451536) (lf 13490512007) (lf 13490512007)) (lf 16443547845) (lf 3391829)) (node (node (lf 8191075032088930599054) (lf 1008911880251244574) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8781650092566125297862) (lf 936836692953399310) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203907735759) (lf 927848735286345744))) (node (node (node (lf 10000343173) (lf 1008913531129298998) (lf 10000343173) (lf 10000343173)) (node (lf 1564843) (lf 1080976072298594380) (lf 1564843) (lf 1564843)) (lf 2023623) (lf 139105067245805)) (node (node (lf 918828891648401546) (lf 9371657637358869921808) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 516139) (lf 1080977173152399438) (lf 516139) (lf 516139)) (lf 1585320401457348688) (lf 3424537)) (node (node (lf 1237015) (lf 8855256894083166552088) (lf 1237015) (lf 1237015)) (node (lf 99135754527527676485861384) (lf 936853181668393022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282160193960349040680) (lf 3473761)) (node (node (lf 1008894837821472912) (lf 1144052854421438494) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 53331750395977) (lf 1044925284241702948) (lf 53331750395977) (lf 53331750395977)) (lf 1657386792527921232) (lf 954852741401444376))) (node (node (node (lf 13355786375) (lf 16913006755) (lf 13355786375) (lf 13355786375)) (node (lf 1417361) (lf 105565331554358) (lf 1417361) (lf 1417361)) (lf 1843417) (lf 9445881521099733975230)) (node (node (lf 113810124955787) (lf 105565197041680) (lf 113810124955787) (lf 113810124955787)) (node (lf 17114325175) (lf 1135023667752370248) (lf 17114325175) (lf 17114325175)) (lf 942115) (lf 3260709)) (node (node (lf 1253401) (lf 864783498035396638) (lf 1253401) (lf 1253401)) (node (lf 7181295691) (lf 140748226887688) (lf 7181295691) (lf 7181295691)) (lf 7449960491) (lf 3441009)) (node (node (lf 125906229469349) (lf 864791195287994408) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912858284177) (lf 936853186835775550) (lf 114912858284177) (lf 114912858284177)) (lf 1675403390463279188) (lf 954870333990141982))) (node (node (node (lf 110512261111941) (lf 138552156905548) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617462112403) (lf 139654889635966) (lf 100617462112403) (lf 100617462112403)) (lf 1728715) (lf 141304224555201)) (node (node (lf 1225023080250834952) (lf 8855337954478412857360) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97926681115943859833552900) (lf 936823495659749384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8929278100447367282850) (lf 3342661)) (node (node (lf 972861642219094152) (lf 927840489888661534) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100344827939109294114897932) (lf 9002947931467330224136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104396091565) (lf 3441023)) (node (node (lf 15503646887) (lf 109963243782216) (lf 15503646887) (lf 15503646887)) (node (lf 696403) (lf 1153029267752779812) (lf 696403) (lf 696403)) (lf 2023543) (lf 107214598930486))))) (node (node (node (node (node (lf 90117) (lf 109962706837576) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 131953476337776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728659) (lf 1153029267886997542) (lf 1728659) (lf 1728659)) (lf 2089207)) (node (node (lf 7379382255801213173892) (lf 1144027568137027662) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089971177395601554) (lf 138551351492662) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 2056347) (lf 9482770506746634698944)) (node (node (lf 9731940489) (lf 1144052853481914384) (lf 9731940489) (lf 9731940489)) (node (lf 125908377247941) (lf 950373879980359692) (lf 125908377247941) (lf 125908377247941)) (lf 7315693605) (lf 3162443)) (node (node (lf 86871821664394) (lf 864791194616905758) (lf 86871821664394) (lf 86871821664394)) (node (lf 8117504253868195217548) (lf 6567707499954620760076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368016167116) (lf 878288798419763216))) (node (node (node (lf 1597587) (lf 112163273736268) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 131954281644144) (lf 15772000427) (lf 15772000427)) (node (lf 679959) (lf 1153052362329145452) (lf 679959) (lf 679959)) (lf 140753999036632)) (node (node (lf 1140957189) (lf 774702708455309328) (lf 1140957189) (lf 1140957189)) (node (lf 34638307680295) (lf 1008916280579457096) (lf 34638307680295) (lf 34638307680295)) (lf 778319) (lf 3244303)) (node (node (lf 117108257235091) (lf 954857689203769368) (lf 117108257235091) (lf 117108257235091)) (node (lf 1646665) (lf 140752454975524) (lf 1646665) (lf 1646665)) (lf 7449927719) (lf 3424599)) (node (node (lf 88521357598865) (lf 9371846796239801221150) (lf 88521357598865) (lf 88521357598865)) (node (lf 1712209) (lf 1153014973027663892) (lf 1712209) (lf 1712209)) (lf 16040943823) (lf 1144021517400522768))) (node (node (node (lf 13221601413) (lf 109964049014856) (lf 13221601413) (lf 13221601413)) (node (lf 1958055) (lf 1144027566593523790) (lf 1958055) (lf 1958055)) (lf 6510288981) (lf 1153060609606910172)) (node (node (lf 9961376916589078724614) (lf 819749699845537808) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4228309023) (lf 138552693751892) (lf 4228309023) (lf 4228309023)) (lf 123709622460577) (lf 3440925)) (node (node (lf 3691241495) (lf 1008911879848591384) (lf 3691241495) (lf 3691241495)) (node (lf 114912455598217) (lf 140753059438696) (lf 114912455598217) (lf 114912455598217)) (lf 16175145189) (lf 3309923)) (node (node (lf 319523) (lf 918828893258481704) (lf 319523) (lf 319523)) (node (lf 62127843418129) (lf 140748629737510) (lf 62127843418129) (lf 62127843418129)) (lf 17248952557) (lf 1144021517937393688))) (node (node (node (lf 22541666230281) (lf 927851487487967304) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974465) (lf 109964049154120) (lf 1974465) (lf 1974465)) (lf 761931) (lf 141304359002305)) (node (node (lf 13892837519) (lf 9371765723749927010320) (lf 13892837519) (lf 13892837519)) (node (lf 17248559295) (lf 9371954909019137376334) (lf 17248559295) (lf 17248559295)) (lf 1876163) (lf 3195179)) (node (node (lf 10330573028832560988168) (lf 900814494077878302) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13758980235) (lf 7674611221371986198536) (lf 13758980235) (lf 13758980235)) (lf 16846282987) (lf 3195253)) (node (node (lf 8412490009117514285188) (lf 918839888374759464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132506252353741) (lf 1044949473497514064) (lf 132506252353741) (lf 132506252353741)) (lf 139104664576181) (lf 138549068849182)))) (node (node (node (node (lf 1106053) (lf 123156846370912) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 900819992575541302) (lf 57728185999397) (lf 57728185999397)) (node (lf 102762089264516544363790356) (lf 1153035865225297962) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247)) (node (node (lf 7379454317793767399556) (lf 138552693514324) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 134702322458773) (lf 8855364996966898057270) (lf 134702322458773) (lf 134702322458773)) (lf 6510321741) (lf 3227907)) (node (node (lf 14027071633) (lf 7600770210677578252312) (lf 14027071633) (lf 14027071633)) (node (lf 8412634141899923931268) (lf 950373880517230612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906709733) (lf 3457357)) (node (node (lf 1288081172555022350) (lf 8855256897381701435422) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8707854109071898083468) (lf 140748226920460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826572574827) (lf 107214464483344))) (node (node (node (lf 4630585349) (lf 16913031348) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 1008916279237279816) (lf 15906218155) (lf 15906218155)) (lf 103367511432038938879508502) (lf 17114833147)) (node (node (lf 112709673787531) (lf 774706006990241808) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107986125593821334) (lf 927853686309896268) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1827023) (lf 3440913)) (node (node (lf 117110136316053) (lf 1144008873553674264) (lf 117110136316053) (lf 117110136316053)) (node (lf 44535120437257) (lf 122606955462698) (lf 44535120437257) (lf 44535120437257)) (lf 15638257831) (lf 3440987)) (node (node (lf 123705863954577) (lf 9371873817837565493278) (lf 123705863954577) (lf 123705863954577)) (node (lf 44535523155985) (lf 1153049057888632852) (lf 44535523155985) (lf 44535523155985)) (lf 17114718415) (lf 107213927677976))) (node (node (node (lf 7231862348606289805445) (lf 113262785462350) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040583339) (lf 1144030865128407124) (lf 16040583339) (lf 16040583339)) (lf 6510288921) (lf 69826975227967)) (node (node (lf 113809185431691) (lf 927836090902626320) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953575607) (lf 1144037463540351072) (lf 12953575607) (lf 12953575607)) (lf 9445746397716005191840) (lf 3408159)) (node (node (lf 12282175639) (lf 7822320290746845429784) (lf 12282175639) (lf 12282175639)) (node (lf 128107132035209) (lf 7674485120582419595272) (lf 128107132035209) (lf 128107132035209)) (lf 16175145129) (lf 3195245)) (node (node (lf 1368227) (lf 138550009200680) (lf 1368227) (lf 1368227)) (node (lf 62128917192721) (lf 140748898172970) (lf 62128917192721) (lf 62128917192721)) (lf 1990771) (lf 819744752982736926))) (node (node (node (lf 84122371432583) (lf 138551888470088) (lf 84122371432583) (lf 84122371432583)) (node (lf 16174653609) (lf 123158188687456) (lf 16174653609) (lf 16174653609)) (lf 12765696389844770111562) (lf 141304358904001)) (node (node (lf 44531361898509) (lf 954868683783176208) (lf 44531361898509) (lf 44531361898509)) (node (lf 614467) (lf 9371954912317672259668) (lf 614467) (lf 614467)) (lf 1892515) (lf 3309881)) (node (node (lf 88520954929289) (lf 1008900885134966814) (lf 88520954929289) (lf 88520954929289)) (node (lf 42336231399437) (lf 7674701293364533772296) (lf 42336231399437) (lf 42336231399437)) (lf 1639370194860933196) (lf 3449251)) (node (node (lf 10847144912192706764834) (lf 1080969474960392232) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 132505178546321) (lf 140751448309840) (lf 132505178546321) (lf 132505178546321)) (lf 16980549813) (lf 107213927809064)))) (node (node (node (node (lf 1597573) (lf 16912842787) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 1008906383632629814) (lf 128104447402149) (lf 128104447402149)) (node (lf 8117540287063797563540) (lf 140750642249784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249001717)) (node (node (lf 2885804043) (lf 138553499082848) (lf 2885804043) (lf 2885804043)) (node (lf 1098977826827436180) (lf 1135023666544410678) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 761933) (lf 3326211)) (node (node (lf 10403094675) (lf 774711505085333528) (lf 10403094675) (lf 10403094675)) (node (lf 5302198343) (lf 14966587448) (lf 5302198343) (lf 5302198343)) (lf 16443613413) (lf 3457359)) (node (node (lf 105014166282395) (lf 918839887703670814) (lf 105014166282395) (lf 105014166282395)) (node (lf 100949364644900102929465358) (lf 1153029266142167052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194347) (lf 107215269789712))) (node (node (node (lf 4630683653) (lf 900827140072210486) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 927853684967718988) (lf 130303739076749) (lf 130303739076749)) (lf 1728663) (lf 17114816747)) (node (node (lf 112711552835717) (lf 7526983229984559317008) (lf 112711552835717) (lf 112711552835717)) (node (lf 171527639580712) (lf 138552156880972) (lf 171527639580712) (lf 171527639580712)) (lf 12986944728738600517712) (lf 3391763)) (node (node (lf 954862087250813074) (lf 1144013271600185368) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 99135164195684672269221896) (lf 140752455024682) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15503777959) (lf 3375457)) (node (node (lf 123708011454617) (lf 8855446048566051340318) (lf 123708011454617) (lf 123708011454617)) (node (lf 62128917192783) (lf 90170691354660) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946257) (lf 900827138058944536))) (node (node (node (lf 9597689991) (lf 123158390112352) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176328683662) (lf 138554572636272) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1777877) (lf 14093884494345342271550)) (node (node (lf 113810124972175) (lf 138550009004048) (lf 113810124972175) (lf 113810124972175)) (node (lf 17114341567) (lf 8265060189303468556360) (lf 17114341567) (lf 17114341567)) (lf 876645) (lf 3522847)) (node (node (lf 12282224791) (lf 1144052854018785304) (lf 12282224791) (lf 12282224791)) (node (lf 8560262142083443769480) (lf 8781316786604770230280) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1925227) (lf 3162479)) (node (node (lf 10773348921001831055364) (lf 1080962877890625576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858316945) (lf 114359947362360) (lf 114912858316945) (lf 114912858316945)) (lf 9224480056519836713138) (lf 918841536971112478))) (node (node (node (lf 84122371432581) (lf 954875284275494988) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174817425) (lf 1008922876843917396) (lf 16174817425) (lf 16174817425)) (lf 2056413) (lf 17249050817)) (node (node (lf 10035389073414974177288) (lf 1144019868133081104) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1613893) (lf 1004396184519131144) (lf 1613893) (lf 1613893)) (lf 1990851) (lf 3227973)) (node (node (lf 720660063086346376) (lf 819754098831573022) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 100344237589254090412032012) (lf 8560226073697495678984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130307900154029) (lf 3359103)) (node (node (lf 12282306727) (lf 9371900844932887904296) (lf 12282306727) (lf 12282306727)) (node (lf 8855446076609906966672) (lf 1153012775078117412) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 139104664461493) (lf 1008913530189774888)))) (node (node (node (node (lf 1597575) (lf 139651064365182) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 112163072344140) (lf 128104447385737) (lf 128104447385737)) (node (lf 974937) (lf 1153051259730493502) (lf 974937) (lf 974937)) (lf 1153056760913527000)) (node (node (lf 10403045515) (lf 139654889193507) (lf 10403045515) (lf 10403045515)) (node (lf 31339772796967) (lf 1135039059707428918) (lf 31339772796967) (lf 31339772796967)) (lf 14832804045) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 105564660236312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15503843527) (lf 130856850292846) (lf 15503843527) (lf 15503843527)) (lf 16443547813) (lf 3424597)) (node (node (lf 8191210140627843104918) (lf 1080969474289303582) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8191291231262545068174) (lf 1153011674090078222) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114734831) (lf 1008913528579162128))) (node (node (node (lf 11074084997) (lf 1080963977066709046) (lf 11074084997) (lf 11074084997)) (node (lf 1400975) (lf 138552156717132) (lf 1400975) (lf 1400975)) (lf 1630359) (lf 141304224719085)) (node (node (lf 918828891648401540) (lf 774711504548462608) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1007679) (lf 138552291098702) (lf 1007679) (lf 1007679)) (lf 1585320401457315920) (lf 3473689)) (node (node (lf 1677910035) (lf 900825488791502872) (lf 1677910035) (lf 1677910035)) (node (lf 128106595147973) (lf 140752455188542) (lf 128106595147973) (lf 128106595147973)) (lf 13282128667113555558440) (lf 3490145)) (node (node (lf 1008911880453079192) (lf 98967590600744) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 62127843418185) (lf 140748495519780) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107241) (lf 954870333587488792))) (node (node (node (lf 13356032135) (lf 16913031360) (lf 13356032135) (lf 13356032135)) (node (lf 1974445) (lf 954863188640956470) (lf 1974445) (lf 1974445)) (lf 15101272217) (lf 9445881521099197104318)) (node (node (lf 13892706443) (lf 138550545874960) (lf 13892706443) (lf 13892706443)) (node (lf 140200551833759) (lf 9371900862525073948744) (lf 140200551833759) (lf 140200551833759)) (lf 106994141370981130044981282) (lf 3326245)) (node (node (lf 31337759285257) (lf 1134999475677626398) (lf 31337759285257) (lf 31337759285257)) (node (lf 5302214667) (lf 7674584199774221926408) (lf 5302214667) (lf 5302214667)) (lf 16040960235) (lf 3457393)) (node (node (lf 99517413499013) (lf 7600878305864728363048) (lf 99517413499013) (lf 99517413499013)) (node (lf 132506252353743) (lf 1062953976402378814) (lf 132506252353743) (lf 132506252353743)) (lf 204517015322708) (lf 1008913529518686238))) (node (node (node (lf 92919001391241) (lf 1144026468625399884) (lf 92919001391241) (lf 92919001391241)) (node (lf 133602945179827) (lf 918839889314283574) (lf 133602945179827) (lf 133602945179827)) (lf 2056403) (lf 17248952545)) (node (node (lf 79724190736521) (lf 8265060158517142978576) (lf 79724190736521) (lf 79724190736521)) (node (lf 117111747322053) (lf 1071979315988381704) (lf 117111747322053) (lf 117111747322053)) (lf 7852597349) (lf 3375433)) (node (node (lf 972865490711134344) (lf 954862087652933662) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 130306155323589) (lf 1153035862943596552) (lf 130306155323589) (lf 130306155323589)) (lf 139104127590605) (lf 3473791)) (node (node (lf 8486322021408760414342) (lf 112162267037772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 679955) (lf 1153035864822644772) (lf 679955) (lf 679955)) (lf 8523800691) (lf 12886310947))))) (node (node (node (node (node (lf 90119) (lf 109964250415176) (lf 90119) (lf 90119)) (node (lf 31338833174537) (lf 16912908460) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 1153049059096592422) (lf 1744981) (lf 1744981)) (lf 2023655)) (node (node (lf 7379454313395251101828) (lf 1008922877850550356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 99517816152213) (lf 1144019870683217974) (lf 99517816152213) (lf 99517816152213)) (lf 9224371956932425629850) (lf 3162371)) (node (node (lf 114909770817677) (lf 774706007527112728) (lf 114909770817677) (lf 114909770817677)) (node (lf 117111747289221) (lf 122606285078542) (lf 117111747289221) (lf 117111747289221)) (lf 7852564549) (lf 3342667)) (node (node (lf 172045) (lf 7600878300367170224158) (lf 172045) (lf 172045)) (node (lf 8707800064226900869260) (lf 7674512144379207122956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007368016167084) (lf 94568939913232))) (node (node (node (lf 7158066364012550996100) (lf 113262785364046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 16913006764) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 974919) (lf 140753864818904)) (node (node (lf 5167521805) (lf 864774701002719248) (lf 5167521805) (lf 5167521805)) (node (lf 855784546461073558) (lf 1080973874617516104) (lf 855784546461073558) (lf 855784546461073558)) (lf 1040479) (lf 3293455)) (node (node (lf 117110136283283) (lf 1008900884732313624) (lf 117110136283283) (lf 117110136283283)) (node (lf 44535120453701) (lf 1004396186532397094) (lf 44535120453701) (lf 44535120453701)) (lf 16040927463) (lf 3490135)) (node (node (lf 106113677910169) (lf 9371864810638310735902) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535523156041) (lf 1153025968144105492) (lf 44535523156041) (lf 44535523156041)) (lf 140203773452495) (lf 878288798956634136))) (node (node (node (lf 11074183301) (lf 109964250579016) (lf 11074183301) (lf 11074183301)) (node (lf 1564815) (lf 1008922876307046484) (lf 1564815) (lf 1564815)) (lf 5973385289) (lf 1139548161054703836)) (node (node (lf 9961593089371192508422) (lf 105564660170768) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8523341879) (lf 1144030866470584404) (lf 8523341879) (lf 8523341879)) (lf 141302345375905) (lf 3473693)) (node (node (lf 10268893331) (lf 1080969473886650392) (lf 10268893331) (lf 10268893331)) (node (lf 128107668906181) (lf 630578718380752904) (lf 128107668906181) (lf 128107668906181)) (lf 15638241481) (lf 3178857)) (node (node (lf 352291) (lf 954857690277511208) (lf 352291) (lf 352291)) (node (lf 62128917192777) (lf 801734202898137130) (lf 62128917192777) (lf 62128917192777)) (lf 17248952553) (lf 94568940027934))) (node (node (node (lf 40133852274697) (lf 954873085252239432) (lf 40133852274697) (lf 40133852274697)) (node (lf 1974417) (lf 112163072409676) (lf 1974417) (lf 1974417)) (lf 680011) (lf 17249067249)) (node (node (lf 7600770206283894702214) (lf 900825488254631952) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 17248559265) (lf 1144052857642664014) (lf 17248559265) (lf 17248559265)) (lf 1925351) (lf 3244331)) (node (node (lf 10330573028832560971784) (lf 918828892587393054) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15772278987) (lf 7674647250169005228040) (lf 15772278987) (lf 15772278987)) (lf 16040943819) (lf 3228021)) (node (node (lf 8412526037914533249156) (lf 927847087629516840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 123709085556881) (lf 1062963872007028816) (lf 123709085556881) (lf 123709085556881)) (lf 134706483601589) (lf 138551552622622)))) (node (node (node (node (lf 1138821) (lf 123158389948512) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 918834391085056054) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726248130400632852) (lf 1153051258388316202) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 1006739467) (lf 138552693776468) (lf 1006739467) (lf 1006739467)) (node (lf 99517749035156) (lf 9371873831031705026614) (lf 99517749035156) (lf 99517749035156)) (lf 794717) (lf 3252619)) (node (node (lf 7674566190327676371080) (lf 7822131139562495524888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8412670170696942895236) (lf 122606553661476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443580645) (lf 3359055)) (node (node (lf 1288081174635470870) (lf 1135007172259135518) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1695823) (lf 7674611223571009454092) (lf 1695823) (lf 1695823)) (lf 69826572574799) (lf 819744752043212816))) (node (node (node (lf 2483134469) (lf 139651064430718) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 1080973873275338824) (lf 11611185293) (lf 11611185293)) (lf 1777863) (lf 16980599027)) (node (node (lf 112711552835723) (lf 810734804009205776) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220062870) (lf 954875284074168396) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 2089183) (lf 3457297)) (node (node (lf 117110136283269) (lf 819754098428919832) (lf 117110136283269) (lf 117110136283269)) (node (lf 57730333745221) (lf 1004417077522071594) (lf 57730333745221) (lf 57730333745221)) (lf 16577847527) (lf 3490139)) (node (node (lf 123708011454623) (lf 8855392005370522796062) (lf 123708011454623) (lf 123708011454623)) (node (lf 53331750412361) (lf 1153051256911921172) (lf 53331750412361) (lf 53331750412361)) (lf 9372026984762366017742) (lf 107214464548888))) (node (node (node (lf 1006706695) (lf 116561118781524) (lf 1006706695) (lf 1006706695)) (node (lf 16040419471) (lf 1080987067414872160) (lf 16040419471) (lf 16040419471)) (lf 5973286937) (lf 14093884496544902529118)) (node (node (lf 87420906365063) (lf 954857688666898448) (lf 87420906365063) (lf 87420906365063)) (node (lf 106115691372703) (lf 138554572800112) (lf 106115691372703) (lf 106115691372703)) (lf 9445746397716005126304) (lf 3440927)) (node (node (lf 10671546515) (lf 8855392002071987912728) (lf 10671546515) (lf 10671546515)) (node (lf 8560262142083443769540) (lf 720657313366704136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789159081) (lf 3244397)) (node (node (lf 1466531) (lf 1144008874627416104) (lf 1466531) (lf 1466531)) (node (lf 114912858317001) (lf 855781796473192498) (lf 114912858317001) (lf 114912858317001)) (lf 8255348851) (lf 878301993499017246))) (node (node (node (lf 110510650499207) (lf 1144024269602144328) (lf 110510650499207) (lf 110510650499207)) (node (lf 12953428113) (lf 131954281709680) (lf 12953428113) (lf 12953428113)) (lf 1827037) (lf 141304358772929)) (node (node (lf 44531361898505) (lf 1008911879311720464) (lf 44531361898505) (lf 44531361898505)) (node (lf 1614019) (lf 1135039061720694868) (lf 1614019) (lf 1614019)) (lf 1990891) (lf 3350935)) (node (node (lf 88520954912905) (lf 1080958479173025822) (lf 88520954912905) (lf 88520954912905)) (node (lf 59929625468997) (lf 1153025967338799112) (lf 59929625468997) (lf 59929625468997)) (lf 139104396091627) (lf 3187075)) (node (node (lf 10847144904496058220550) (lf 138551351377960) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 132506252353681) (lf 140753327358060) (lf 132506252353681) (lf 132506252353681)) (lf 16443547829) (lf 105564391890984)))) (node (node (node (node (lf 1138823) (lf 16912842915) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1080963977670688822) (lf 15637749927) (lf 15637749927)) (node (lf 9003002018649834406036) (lf 140751447654456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249001705)) (node (node (lf 9597722763) (lf 1144037463741677664) (lf 9597722763) (lf 9597722763)) (node (lf 134152566636692) (lf 9371900852629469298742) (lf 134152566636692) (lf 134152566636692)) (lf 15101305045) (lf 3350935)) (node (node (lf 12013707411) (lf 864783497632743448) (lf 12013707411) (lf 12013707411)) (node (lf 13893181639) (lf 122608298491966) (lf 13893181639) (lf 13893181639)) (lf 15906676933) (lf 3539279)) (node (node (lf 105014166282391) (lf 927847086958428190) (lf 105014166282391) (lf 105014166282391)) (node (lf 100949364644900102929432590) (lf 9002947933666353479692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735783) (lf 900827137522073616))) (node (node (node (lf 4630814725) (lf 918841538581725238) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 954875282731991116) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2023647) (lf 1144052860663513322)) (node (node (lf 774698310208405636) (lf 8855148803294062952464) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 171527639466008) (lf 1144026468424073292) (lf 171527639466008) (lf 171527639466008)) (lf 12986944728738600517712) (lf 3375385)) (node (node (lf 954862087049461892) (lf 864791194214252568) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99135754527523827993837576) (lf 130856849883192) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1908841) (lf 3408225)) (node (node (lf 123708011454609) (lf 9371954882630858309662) (lf 123708011454609) (lf 123708011454609)) (node (lf 53331750412305) (lf 855774099891798052) (lf 53331750412305) (lf 53331750412305)) (lf 13577312605488510992464) (lf 918841536568459288))) (node (node (node (lf 10134560903) (lf 131954281570416) (lf 10134560903) (lf 10134560903)) (node (lf 1417385) (lf 1144046258291196016) (lf 1417385) (lf 1417385)) (lf 14564368537) (lf 115457101795695841518534718)) (node (node (lf 13892722831) (lf 1144008873016803344) (lf 13892722831) (lf 13892722831)) (node (lf 140200686117023) (lf 8855355999663247949896) (lf 140200686117023) (lf 140200686117023)) (lf 876647) (lf 3178789)) (node (node (lf 12282159239) (lf 774711505487986718) (lf 12282159239) (lf 12282159239)) (node (lf 1663051) (lf 1153002877594271752) (lf 1663051) (lf 1663051)) (lf 7449976939) (lf 3285391)) (node (node (lf 1315106069256880132) (lf 138550546071592) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123709085573321) (lf 127554087092280) (lf 123709085573321) (lf 123709085573321)) (lf 2007157) (lf 927848736225869854))) (node (node (node (lf 92919001325701) (lf 1008918479804039244) (lf 92919001325701) (lf 92919001325701)) (node (lf 1080969475229286544) (lf 1144030865665278036) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 1810587) (lf 141304224686305)) (node (node (lf 1225023080250851340) (lf 7527172381168909221904) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 46734412161093) (lf 936823494854443016) (lf 46734412161093) (lf 46734412161093)) (lf 1990819) (lf 3260741)) (node (node (lf 7969714099905612644488) (lf 105565197156382) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 100344827885064449117683724) (lf 8707800026287440527368) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104396091621) (lf 3383707)) (node (node (lf 100616656707719) (lf 100067639132214) (lf 100616656707719) (lf 100616656707719)) (node (lf 8855446076609906933904) (lf 1153014974101405732) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 139104664330421) (lf 13087703212)))) (node (node (node (node (lf 1204363) (lf 100067639058486) (lf 1204363) (lf 1204363)) (node (lf 15637749897) (lf 113262583971918) (lf 15637749897) (lf 15637749897)) (node (lf 729111) (lf 1153051260133146692) (lf 729111) (lf 729111)) (lf 140753999134952)) (node (node (lf 7453250302387237781643) (lf 139654889193539) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 9372026953419035902006) (lf 34638441930791) (lf 34638441930791)) (lf 16980353237) (lf 3178765)) (node (node (lf 1220629) (lf 900814493675225112) (lf 1220629) (lf 1220629)) (node (lf 13893165191) (lf 134155385176180) (lf 13893165191) (lf 13893165191)) (lf 15369543845) (lf 3473749)) (node (node (lf 8191210140627843104910) (lf 138551351296030) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8781650092566125297806) (lf 1153051256509267982) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194319) (lf 1080971122617221136))) (node (node (node (lf 13221568645) (lf 1080971125167358006) (lf 13221568645) (lf 13221568645)) (node (lf 1958059) (lf 1144026467081896012) (lf 1958059) (lf 1958059)) (lf 2023575) (lf 9445872513900345131228)) (node (node (lf 1171471) (lf 6715371526736136437776) (lf 1171471) (lf 1171471)) (node (lf 417835) (lf 1144027567935701070) (lf 417835) (lf 417835)) (lf 141302345474257) (lf 3522841)) (node (node (lf 2080579607) (lf 918839887301017624) (lf 2080579607) (lf 2080579607)) (node (lf 110514274869385) (lf 140751649931332) (lf 110514274869385) (lf 110514274869385)) (lf 16175145191) (lf 3514795)) (node (node (lf 1008911880453079184) (lf 819749701456150568) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388905489) (lf 91270202982438) (lf 44535388905489) (lf 44535388905489)) (lf 16175194345) (lf 1008913529116033048))) (node (node (node (lf 7305658333200028598407) (lf 139650862964862) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581225) (lf 1080963978207559734) (lf 1581225) (lf 1581225)) (lf 1777865) (lf 9445881518900173848766)) (node (node (lf 10671480967) (lf 1144013271063314448) (lf 10671480967) (lf 10671480967)) (node (lf 17114325151) (lf 8855446071655795523656) (lf 17114325151) (lf 17114325151)) (lf 1892581) (lf 3162407)) (node (node (lf 10330428896601853558792) (lf 98967590518814) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 99740291179273090748661770) (lf 1153011673687425032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846266603) (lf 3482023)) (node (node (lf 125906229502117) (lf 8855256902879259574312) (lf 125906229502117) (lf 125906229502117)) (node (lf 123709085573265) (lf 140750240350270) (lf 123709085573265) (lf 123709085573265)) (lf 16980549875) (lf 1080971123556745246))) (node (node (node (lf 110511187435657) (lf 954876383787122766) (lf 110511187435657) (lf 110511187435657)) (node (lf 819754100241744018) (lf 954868686333313078) (lf 819754100241744018) (lf 819754100241744018)) (lf 1728667) (lf 17248952513)) (node (node (lf 9731956873) (lf 8855355968876922372112) (lf 9731956873) (lf 9731956873)) (node (lf 112713432342661) (lf 140746615840776) (lf 112713432342661) (lf 112713432342661)) (lf 7047258149) (lf 3408201)) (node (node (lf 972865490711117960) (lf 1080962877219536926) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 114912724033677) (lf 1153049057083326472) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590573) (lf 3506559)) (node (node (lf 1384489) (lf 113261778665550) (lf 1384489) (lf 1384489)) (node (lf 1745107) (lf 1153049058962374692) (lf 1745107) (lf 1745107)) (lf 8523800679) (lf 12886311075))))) (node (node (node (node (node (lf 155655) (lf 116559776604244) (lf 155655) (lf 155655)) (node (lf 57728185999399) (lf 139650057732222) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135043605) (lf 1153025969620500522) (lf 64327135043605) (lf 64327135043605)) (lf 2023607)) (node (node (lf 7379454317793297612932) (lf 1080980469741125716) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134702322573477) (lf 8855337975369133785142) (lf 134702322573477) (lf 134702322573477)) (lf 1810525) (lf 3187075)) (node (node (lf 114909770817673) (lf 810734804546076696) (lf 114909770817673) (lf 114909770817673)) (node (lf 8412670172896167502018) (lf 1004396184921784334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852564517) (lf 3375437)) (node (node (lf 156136825323532) (lf 7822239229252087496734) (lf 156136825323532) (lf 156136825323532)) (node (lf 8707854109071898132620) (lf 1153002877862707212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8855504637150434525356) (lf 107213927612432))) (node (node (node (lf 1089541) (lf 116561320247380) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 139650863038590) (lf 11611234469) (lf 11611234469)) (lf 581655) (lf 2056315)) (node (node (lf 9887797105876965343236) (lf 1134990678644949008) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107989974220161190) (lf 138551888445512) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 778271) (lf 3326223)) (node (node (lf 99516071190661) (lf 1080958478770372632) (lf 99516071190661) (lf 99516071190661)) (node (lf 57729259987013) (lf 1071979318001647654) (lf 57729259987013) (lf 57729259987013)) (lf 16577798375) (lf 3359067)) (node (node (lf 123705863954585) (lf 8265069173412979130398) (lf 123705863954585) (lf 123705863954585)) (node (lf 53331750412365) (lf 8781587009179482718228) (lf 53331750412365) (lf 53331750412365)) (lf 17114718439) (lf 878294296514854936))) (node (node (node (lf 13221666949) (lf 112163273834572) (lf 13221666949) (lf 13221666949)) (node (lf 1958079) (lf 1080980470345105492) (lf 1958079) (lf 1958079)) (lf 5973385241) (lf 1153060609204256988)) (node (node (lf 9961593097067773902854) (lf 900814493138354192) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8523341855) (lf 1080987068757049440) (lf 8523341855) (lf 8523341855)) (lf 9445746397716005191888) (lf 3522845)) (node (node (lf 10671562903) (lf 138551351246872) (lf 10671562903) (lf 10671562903)) (node (lf 119310502109321) (lf 7674476113383164837896) (lf 119310502109321) (lf 119310502109321)) (lf 15638241449) (lf 3211625)) (node (node (lf 417827) (lf 1008900885806055464) (lf 417827) (lf 417827)) (node (lf 53331750363153) (lf 855777398426681386) (lf 53331750363153) (lf 53331750363153)) (lf 16175145169) (lf 107213927727134))) (node (node (node (lf 40134926016521) (lf 1008916280780783688) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953428137) (lf 113262584037454) (lf 12953428137) (lf 12953428137)) (lf 1007699) (lf 17249067233)) (node (node (lf 1187857) (lf 918839886764146704) (lf 1187857) (lf 1187857)) (node (lf 140750441922720) (lf 8855446078252865290324) (lf 140750441922720) (lf 140750441922720)) (lf 1990887) (lf 3162419)) (node (node (lf 88520954929301) (lf 927836091842150430) (lf 88520954929301) (lf 88520954929301)) (node (lf 13893197963) (lf 1153019370268934152) (lf 13893197963) (lf 13893197963)) (lf 9224444023324234301610) (lf 3277173)) (node (node (lf 8412526040113556504708) (lf 954868685393788968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132506252353737) (lf 1071971071261786192) (lf 132506252353737) (lf 132506252353737)) (lf 16980549861) (lf 1144021518340046878)))) (node (node (node (node (lf 1204357) (lf 131952939393136) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 927841590339813430) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704470204565) (lf 1153052357899960362) (lf 134704470204565) (lf 134704470204565)) (lf 17114783927)) (node (node (lf 2885787659) (lf 1144030866671910996) (lf 2885787659) (lf 2885787659)) (node (lf 134152566751396) (lf 8265096208204882935862) (lf 134152566751396) (lf 134152566751396)) (lf 6241820749) (lf 3285391)) (node (node (lf 10109185075051545919507) (lf 8855148807692109463576) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 8412670172895966150788) (lf 122606687879206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241477) (lf 3408207)) (node (node (lf 1288081174635470862) (lf 9371765731446508404766) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 100949364644900102929465414) (lf 936825693676175372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13503584176538450182222) (lf 878301992559493136))) (node (node (node (lf 4630618117) (lf 105565331415094) (lf 4630618117) (lf 4630618117)) (node (lf 15906218149) (lf 138551888281672) (lf 15906218149) (lf 15906218149)) (lf 2023641) (lf 16980599019)) (node (node (lf 112709673787525) (lf 6715326490739862650896) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653868811560468630) (lf 1008918479602712652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826975) (lf 3522833)) (node (node (lf 810731505810817156) (lf 105565197107224) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 57729259970569) (lf 1044957720505810986) (lf 57729259970569) (lf 57729259970569)) (lf 16040911047) (lf 3539291)) (node (node (lf 106113677861009) (lf 1135023664933797918) (lf 106113677861009) (lf 106113677861009)) (node (lf 62127843434569) (lf 1153052356423565332) (lf 62127843434569) (lf 62127843434569)) (lf 1974385) (lf 878301993096364056))) (node (node (node (lf 2617319431) (lf 116561320345684) (lf 2617319431) (lf 2617319431)) (node (lf 16040386703) (lf 138553498894432) (lf 16040386703) (lf 16040386703)) (lf 15101272277) (lf 14093884496544902398014)) (node (node (lf 9731956871) (lf 1008900884195442704) (lf 9731956871) (lf 9731956871)) (node (lf 140200686117047) (lf 1144046259633373296) (lf 140200686117047) (lf 140200686117047)) (lf 9445746397715736690848) (lf 3473695)) (node (node (lf 12282159251) (lf 1135023664531144728) (lf 12282159251) (lf 12282159251)) (node (lf 7969930299079227113608) (lf 7231790284410349322248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638012073) (lf 3309933)) (node (node (lf 1315073083908046852) (lf 819754099502661672) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 123709085573325) (lf 936846589766008882) (lf 123709085573325) (lf 123709085573325)) (lf 7852679219) (lf 107215269904414))) (node (node (node (lf 92919001325703) (lf 927853686511222860) (lf 92919001325703) (lf 92919001325703)) (node (lf 12953395345) (lf 16913006772) (lf 12953395345) (lf 12953395345)) (lf 1810643) (lf 17249050865)) (node (node (lf 44531361882121) (lf 1080969473349779472) (lf 44531361882121) (lf 44531361882121)) (node (lf 1630403) (lf 9372026969911710318676) (lf 1630403) (lf 1630403)) (lf 1925315) (lf 3547567)) (node (node (lf 119307817394325) (lf 138550009118750) (lf 119307817394325) (lf 119307817394325)) (node (lf 59928551661581) (lf 7674728314962298044424) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639757) (lf 3219847)) (node (node (lf 88859811120682653817520134) (lf 1144019869743693864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8265082710607389065360) (lf 140753461575790) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16443416757) (lf 107215269986344)))) (node (node (node (node (lf 1204359) (lf 16913031340) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 138550680322102) (lf 11342749833) (lf 11342749833)) (node (lf 9002984002601856041108) (lf 1153029269497610302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17248985321)) (node (node (lf 11476770955) (lf 138554572824688) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 8855446061760190873654) (lf 1499191) (lf 1499191)) (lf 15101305037) (lf 3449251)) (node (node (lf 12013723795) (lf 98967590469656) (lf 12013723795) (lf 12013723795)) (node (lf 15503794375) (lf 116012436684880) (lf 15503794375) (lf 15503794375)) (lf 15906676901) (lf 3375445)) (node (node (lf 105014166282383) (lf 954868684722700318) (lf 105014166282383) (lf 105014166282383)) (node (lf 131405666967751) (lf 1153055654421626892) (lf 131405666967751) (lf 131405666967751)) (lf 16175194343) (lf 918841536031588368))) (node (node (node (lf 9463472261) (lf 954870335600754742) (lf 9463472261) (lf 9463472261)) (node (lf 1400999) (lf 1008918478260535372) (lf 1400999) (lf 1400999)) (lf 1826967) (lf 141304224768245)) (node (node (lf 918813498284261508) (lf 1134993977179881488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 516147) (lf 1008919579114340430) (lf 516147) (lf 516147)) (lf 1585320401457348696) (lf 3408153)) (node (node (lf 954862087250813060) (lf 7822239225953552613400) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99135754527527676485877768) (lf 17181696056) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129453998121) (lf 3440993)) (node (node (lf 864779649745617040) (lf 1135039058096816158) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 62127843434513) (lf 936838893184614436) (lf 62127843434513) (lf 62127843434513)) (lf 1657386792662138960) (lf 927848735823216664))) (node (node (node (lf 11208302727) (lf 131954483134576) (lf 11208302727) (lf 11208302727)) (node (lf 1581229) (lf 139654889570430) (lf 1581229) (lf 1581229)) (lf 15101272265) (lf 9445881521099734106334)) (node (node (lf 10671480971) (lf 819754097892048912) (lf 10671480971) (lf 10671480971)) (node (lf 12819292319) (lf 8855392028460266979400) (lf 12819292319) (lf 12819292319)) (lf 942187) (lf 3227941)) (node (node (lf 6715326495144419672198) (lf 6715371534432717832222) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5302231115) (lf 936836692550746120) (lf 5302231115) (lf 5302231115)) (lf 7315742763) (lf 3375473)) (node (node (lf 99517413531813) (lf 1144013272673927208) (lf 99517413531813) (lf 99517413531813)) (node (lf 132505178595529) (lf 17181179960) (lf 132505178595529) (lf 132505178595529)) (lf 204517015437412) (lf 954852741804097566))) (node (node (node (lf 110511187370117) (lf 1080976073842098252) (lf 110511187370117) (lf 110511187370117)) (node (lf 11289920813158002606098) (lf 138554572701808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 2056415) (lf 141304224686273)) (node (node (lf 1225023080250851336) (lf 8265042144118633463824) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97926681079912863791333380) (lf 950373879711924232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1597603) (lf 3293509)) (node (node (lf 972865490711134356) (lf 900818892124389406) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 100344827939109294114947084) (lf 8781587002582412951560) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091597) (lf 3408255)) (node (node (lf 12282290311) (lf 12886376620) (lf 12282290311) (lf 12282290311)) (node (lf 8855446076609772716176) (lf 1153025969217847332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9298262528114529304756) (lf 100067102187574)))) (node (node (node (node (lf 1597579) (lf 12886376611) (lf 1597579) (lf 1597579)) (node (lf 1342130965958639626) (lf 116561118855252) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 680007) (lf 1153051260938453072) (lf 680007) (lf 680007)) (lf 140753999134936)) (node (node (lf 1155085) (lf 139654889758846) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 918844288031883336) (lf 31339772698647) (lf 31339772698647)) (lf 16980353229) (lf 3244301)) (node (node (lf 5704458261) (lf 918828892184739864) (lf 5704458261) (lf 5704458261)) (node (lf 15503777927) (lf 17181696160) (lf 15503777927) (lf 15503777927)) (lf 9003074085041038983332) (lf 3539285)) (node (node (lf 8191210140627843072142) (lf 1144019869072605214) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8781650092566125265038) (lf 140748226986004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203773485263) (lf 138549405024272))) (node (node (node (lf 10000375941) (lf 138551552819254) (lf 10000375941) (lf 10000375941)) (node (lf 1564839) (lf 1080977171810222158) (lf 1564839) (lf 1564839)) (lf 9076798002143725928598) (lf 1153060609606975724)) (node (node (lf 43432789811215) (lf 864783497095872528) (lf 43432789811215) (lf 43432789811215)) (node (lf 1007667) (lf 1008922877649223764) (lf 1007667) (lf 1007667)) (lf 123709890896033) (lf 3375389)) (node (node (lf 1677910023) (lf 927847086555775000) (lf 1677910023) (lf 1677910023)) (node (lf 128106595147913) (lf 140751447679056) (lf 128106595147913) (lf 128106595147913)) (lf 15638257865) (lf 3539297)) (node (node (lf 1008911880453030032) (lf 105564660367400) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 62128917192781) (lf 936839992696242214) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856721) (lf 1080971123154092056))) (node (node (node (lf 1122313) (lf 139651064529022) (lf 1122313) (lf 1122313)) (node (lf 1384593) (lf 138550680387638) (lf 1384593) (lf 1384593)) (lf 14564270233) (lf 9408965512754617893054)) (node (node (lf 113810124955783) (lf 864791193677381648) (lf 113810124955783) (lf 113810124955783)) (node (lf 1144019871287656606) (lf 8855446073854818779212) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1925349) (lf 3211559)) (node (node (lf 10330573011789929414664) (lf 819749700785061918) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893214411) (lf 7674593206973476683784) (lf 13893214411) (lf 13893214411)) (lf 15906726091) (lf 3506545)) (node (node (lf 6641602578041397330052) (lf 9371765736944066543656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 123709085556937) (lf 936856485370658884) (lf 123709085556937) (lf 123709085556937)) (lf 16443662517) (lf 138549068587038))) (node (node (node (lf 110512261243017) (lf 1008919579315667022) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089971177462849698) (lf 1008911881861857334) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 2056395) (lf 17248821441)) (node (node (lf 114908697059465) (lf 8855446040869469945872) (lf 114908697059465) (lf 114908697059465)) (node (lf 125908377215173) (lf 140752454746120) (lf 125908377215173) (lf 125908377215173)) (lf 7852630117) (lf 3424585)) (node (node (lf 10671579283) (lf 138550545989662) (lf 10671579283) (lf 10671579283)) (node (lf 130305886822541) (lf 1153051256106614792) (lf 130305886822541) (lf 130305886822541)) (lf 130307497500845) (lf 3539327)) (node (node (lf 31338833174565) (lf 116560313548884) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 1153051257985663012) (lf 1728707) (lf 1728707)) (lf 8523800631) (lf 12886310979))))))
set_option maxRecDepth 524288 in
private def p23301 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa02013c50b0b0d001e013823916c602ec0038b5b047e09145af81cf169502ee0138b69000e2d6c0ff823f16bd02e605c800d017500ce22e843e804f009c5ab82e516f5009e5b582b916c600cc0fe80270daa1db436e81e880672da4126800716b626fc0ff82b900662d7a0f4c1e916d109365b4800716b607041268b63045608a45ba8561168d1346023817885130734144424d96d2001c5ad84d116be07fc12681cf09fd134611f824c83a315642e14027800e2d6c0e08026839f01440e081cf03da134426a81d10abe170a0e7c1c10dba1b7c3b6876f0daa1b8c0e884d30b85009e0e88539039e140c5bc802716e90a2608a828918e9170e049821e8b1f125420a45858c0e159622e854f0c411586281802d03aa1b543b686dd03d3001c5ad823704722d7c5b581ff03d1157e04b86d48abb1cc437b455383de1b5229dc03f025d0c3e2ab856a80630c6401240278a26001c5ad8027006a00c40168b6f16a22d1c176840f061d14e60e0850703a11486286855089f716ec2a8438b808e15921bfc61d085e18921b6c49f0c81093615c8b6a83d71a1400441e983860a740f581e90a4601445bb824d16950cb6176830f86fe0c3a193c45108290be634c86bc854318fc2398646853f0bb4187405b80b610fa14dc4d70bad0a1e2928550844b1d543b341f18d2a1d420f7c76d0db907860e480490a3a07920efc55d0abe12120ecc1550559071e36f876f0dc5001e00381c7000e0ae4019c23716c5001e0198b6b000e2de428d868d03920adc5b2828718d900ce346803316ea08e45b181d9008201245a38b6f070a0dbc63589fa83b3001c5bc823916c6146c34681c903ce0a1c63d403396be001c5bc8b7b0a36070c3468b690392170c31d85850aa6156c2b08b7716c6148c1228b4b0126014410f86e30d121b7c63381f103fa0a6c0f0828716c9001e5af80070d1a07240f7803316e6086428881e300820762019cb69040e148427d800716a2077c29d8323044a176c3b086870dba2da427d800716a2081c29081df0a760c8c11285db0ece1a3c37a853905420a7c14e85d5071609dc0198b6e84ef0bb4024851d061500ce0038b51064608943468b69040e13ec2ea8af915ea2bdc17482f300660cb419382f908561c84391869b0d2e1ccc388877904ee163c5ba836d096629245bd86711489163e3a987410b5e148427d81c315f2145c2c385530ab6158426d8b7716c61734633864f0b1e0d5c1c844ff848a2d2a1c5c00716a20da41c58b6f05d200cc17c438b800e2bdc17680490a3a0e2c1864225880a101c5b7821185da012428e830c83bf13ec0038b510e8e1a243a587630bb6175c202840709ae2dbc17680490a3a0c3c1b481df0ad62dd20efc37f03bd07be5af81c3000e2d440f781fd04322dcc27d8521044a10142038b6f05da012428e830d064614ec1088744844b08945af438b8936114c20a422583de08645b9852103fa070c108822484ef114c20b422589f61d842ed41ef800e2d443468b6918e62dbc282840703de2dcc2ed82070a42070c3b082118d0e1b740f541ef800e2d4434681c90a22078c02081df830a2d1a0eccc77168d025e3b686e0800f1a340e48045012e2dd428b81e303ce0864142828b16e62d945bc84fb000d025e022868d039207645a381df050a0a2c5b28b7909fe001c0f184df057a2d8c04b8224838f08fc5b540078b9e071c0038b6883bf07645a380450d1a07240f381df0a3a15a412f80b50176007404c813509360e020ecc38b18f22d8c022868d16d20a141458b6516f2071c2e784ff03b231cc003c1fd042208645af8b730536175c3b086870dba1b9c0f7800704ed07665b2809f0ad21a345b481c916de0e141b781d903c6084410c8b5f0536283430382ab086218820ecc68d16d214440ec8b731386081c11b8b5e98f331f41c5c09f008a1a340e481e70a3a2dbc1b78c78870b0e2c238838498f315a450289fb093e0e2a346c1c9045a2d1c63c868d16de147463f825503c931fe1168b47044e31ac5b146a18e621a8263ec28518f51a361168b47044e2d8c3468c6b98d631ee15e8b6498d70a1463b46f38ed21bca346c22d168e00bc1178b7506de1404174822716c631e42ab81c904aa0794270851b16f215ac3a6868d0de60be415e840716ca31ac5a84c79808a31de0c28b5098eb17441404c738392012428e81e298e31d3436bc7690dad31be281803103a931b62e88281001e079a635c115050131a624a844f0991319e0e2805103d931963548c638eea1b22630c48107051c063ae870098bf12a422b83e90991317625483cf06be0e6a62dc0b7092e06f21a2c4ab187d0cee1a2833b087d158e2b185ac986330c40d08c59830200920f7c52103dd1596176840f0a320c3a2b1c5650ac6121262bc45f02f1315622f817a98a71cd4628c7710e31313e248840b030e313638d876b0d85312e2468187096a312636087710e69311e1ab8372988b0d9c1d04c4389560c541af83cd0735310625483d5187f0c541cf4c3d862a30ee25483d5073530e625483df092e131a61bc35f070130d6230817a9867193c0bec6d10e7a1df20b9c17d086205ca618c14d02fe06822b7c56f0af613e2617c5710afa13e2616c4a10886122425b4c2b82860632614c4a10796112c25d4c27891612841e08c25889612ca0e9c1c103a5) (q (ReplayFast.packedGroup 6 0xf645b948bb88aa22ea674c629094a12bc327864d0582163464b819e987f12bc0718c3e99cf0fe42054ce5895e126422d81a70995338e0a381a3095e0b04068819e882310445b182ff0b0d338603380f899bf1bfc3b586aa99bb0c4c19b4cdb8746129c4e583db07c6286450e8a1b00ce02fc1898357014a03cc1c8870d0d5130ce2498c328eb31dac3ac4cd98362317a4dfc9bf02c2291466bc11d190b114c6424027804e0a8266ac4610c3d334e2f585e913fd33460e4828e999f188c294843e999b1984665c6030c3d332617a8330993b19bc64e4c2b894e32fc6158a270582328a663c49f093a286c17a8a1e998b0efc1e283b3143628646218a1c99730a3c65c82908d230024398869098f712342538c7a917717d445d441587fa127420a45bb8b760a82661c8d5014a28f2660c8c3014a283265fc4a7059230aa65ec3f9023a103265dca1b017202941e08b88997301140f14cb782962822357c6ef0d5d1c363ba870c82cb018c033891c82bb059420e815c996b17ac4fb4cb383562312658c675139532161fe8c8496c70ff45b14caf814a0eac07a41e987fa07a23adc75d0eb532b6218843d0c3d32ae24f85770c7932a6302853d0c35329e0a08c72994b0bfc2084ca3895a19843018658864f05840b1811d023e01a44fb8a1f14320ff424e85f5064d32862f58a06993b0a8464e861e990b17a46424c9f888e26fa45dc3fd093a22ea64dc147095e068c0cc817b02ee032464d4c9d8aea15b46344c9b824201aa64cc3d70689325e0718a1c992b0ff445d4c938c520b1c5bbc4a516ed32462ea8640824b04b40928024991f12743224c33814a061a153c5690c890a96152843d054d2dde619818c8cc7183c33149c788aa05da331c4ad0cc6271a039c07d18a901ae039806b004927361fc82f508111c862d086088c1b1dd4390842a8c13182430684f8882b115420a49cb89520f9c22b84c693931dec389c75d0e25271e3158658938b17d44e0c49d0c8126fe08f8160937b02e44aac0a51715244e33c8499099522ee0958414896711241e284b28fd3034c62147478a561542371c065000d1b4631686408d93181c30f4699892e0f8c26344fb89f6273425286c90e8e26fc34c89c70cfe116430f8607137a06b44aa82c918561b4439e877d0c521b8a370c54316ee13e234cc9bf139212c436487e90d3206e413089be8d331d1c1bf8535091a1fa448984fb139a129437087330e6e1dd43b587730dfe1ae434c89cb0c3d1a6636489bf035222ec3f489130896114c22e89c513821a6403283c719130cdc643c42702bd272e27d89cd094a17e43038c8713791b2636489c7095215844e546c98fd2244c6448955027a26fc27d89cd094a123437087330eea1b240c682c113920b9a646c06502bd322e1888336991326fc4e489bf05a20b9a643c629058a193a5bbc56d0c5e18f23f4c9bf0fd2272633989ca938712bc16689c300a6067a4e1c4af059a1d54126817f00491fa64e58c8712aa1d1c230861f0c0e26f427d89cd05920dfc4df84a518561b243ba87330fd206cc0d789c7117612343f589c10a9227241e584b88fd711241e384b48fd313ec4e684a5190e25543a384610c3e181c4de82c9086a30ac36487750eae18041bf85270a6a1fa43f58561138e0a842b4856f0b82270c4e48b770b71321e3a384610c3e181c4de89bf09f627340d282c505a22f72642c49d0829320e06a8c42990312343704c7f81a206fa63ec475090619122c7c3fd0b1d31ee370813d0e7e0634369c6ef0da531e624b83e5099131de241864098e7123422586e102c231b639b8c6b8ed61ae2634c6050c0213e2633c42b0d6a1dd439047658ed21d925bcc4ad05aa066c241865896ef0efc1dc89c90a9227023b0c7610d912dd6319863109f113ee4df86690c0612b43a389cb0c560a8427d865696e7034c1cd4b6987fa2da25b5c311087d2da624d841496cb0ff420a4b6385f610425afc3fd08212d6e39e873a804f127c2ad85bb004d09f608a827c9697170c35b408b82a20c6421f40898112002c0454b47895a0b7432c4af98932190231fc5430c7d13ee30f837f08ba149428584fa95ef090c1564af58b42169c27c49bb80ca0cca3b7c5df0bda13e23b3c59b0cad16463328603095a17742f3862b0b2117de311850d0bed164632b85910b2a13e23b1c46102ed1a2625286888ec31dd43994755895e0b340a9819a8ea717e43114689896e1ccc3ba86c90ee61a223a8c4610c491d1e3a389ba8dbb12a436e474b830203240cc47478bd6272a347c44707f21a3a3a2c45d0a92188a3a0c7330e371dd43b946f781d2061a373c49f0aee190a371c4a50bfe0b2432746e1889612da36ec453092a1b7236fc4a90ac11b7633f84ca8d830ce435ec7190d371dc437e4699823a047c489868588c21a1234bc76b0e351a561fc8443081a314c616468f881a0584346c7190ee21ada344c18d0852193a343c7190ee21b2a2b0c4590ac11a160d28647828e05da31fc603095a14f427c86330b22195a312c14b02ed187605f80f68bb717742f384f88b9b1cf436845c38ee21b022b0c4990ce2132a2afc14b0c1e0aa229cc6c90eea1afa299c4a918d114c630184ff8bde1356229861e89a70c4c199424d8302066a0f4c49b05f6104a0e7c367187904662998531087d02ee27684f10232) (ReplayFast.packedGroup 6 0x10fa3b4c11d082d1d7624a84c68e87053c012461788a6185c1a48b5e8e7b118467f418b8946062a398c45519f110461fe84108e5f1184640472d82a6270a395c4a118e51ca62578c308e4f0fe462746958942312a31fc6650c7d12ee2448694843f12843f5408b895e022a0e0c1c118dd063e253818e83db128425d41c3838607b20e2c1c5043d0bde17482f683ab07040ea439189460e42206c3f9081910261fc84088973128425c464f894a193a391c4a70315064625381908ca31294328464d894a193232ac4a50ca90e562518394871f128c1c7439389460e4a385c73d0e451ace39e86b28d171da434547098eba1c2a356c75d0d5910ae3b5842a8e071dc438146938ee21a4a382c7710e111bb63ba8704821f1dd408746b18dda1ac237cc6ed0df11a9639886a486bb1db41ae41eb8eda07aa26dc74309b511ae397846a8e4b1cac23547238e5a11aa382c72708d51c0e394846a88571c8c21546b38e4a10aa1aec70306b91ac6382835c821f1ac408746938d66043a004c69300111a2e3458008896712842594d1582860636253818c9a27112c25ac4a109692d8e228849b16c534460a3819a8ca712943294ca5893a329263cc4a918f133c62308cf0864f117c193428787ae0a1a126c4af049909f60e6827c922712a448941d1838a074263ac1cd18e931162558c4483cf07240f341e583920792183c2ed060d0c36176830c8ba710042e9411b8806046a0f1c1c903c507ee0e581fa899b12a426644cb8952132a264c4a90991131e25484c688270ff4209441787fa105a184c2ed06110c2e176830a873712ac1cd44cf8952133a190c2ef06410e76255839c873312ac1cc439f89560e7a1d0c4ab0741197e256865e8caf12b432b465b895a196a140c1cd05010a0e0e6828284ff073413f4d0f829630d20cfc4af033d06662578198833712bc0cd419d895e067232cc4ad0cb11976256865c99b7115c66d4ca38c56328a331c2cf0cc530e622b8c389a1b00340724d0b807a02022cac6330c62165431f876f06fd34260a982d7034312bc0d04d07862e10fa612c141089612840b18c6d184934162a4861a9a0700dc0404ca587fa17c46524d0189560c5421f4cff82ee05cc21e805f0c4214d419c4cf982ee05ec091806a8e9712bc3a54cf780be0bcc1a74cf5867e10fa674c2b102821a3a66dc4a9092e0f7c2644ca789420ac46534cb3858628223acc6fd0d6e057c213813d066e25841e48cb28dff16dc3ac86fe998b17541bf469989521a6234dc313188e0ccc34d8708996309945124c9780be03e2644c14b02f13206301861f0c46177c31f4c778d7a0cc24e0c4a11901032606480cd819a009225bc4a1096d1dce1af8497079e0e023b3c4a7027a063239dc5e913811c66317862d09f11bbe3b586fe8b7719bc2dd837e8d8f1bbc36346b9893232c22b0c47518ed102e03488c6864f051c0d1807d02e90a1e2ce8c3e84eb1dd425287730c9d09961328a21095212643388459098e102c14383e904e90a1e2058265144212a422c867109320c9c31586030cae32d431e861b0a160a1a193c4fb143215841328a21144e1164338832719f1192e635815c864f246c22682b102820c9c35a87750ee6338a205c2651442116433884990952131c2b0891b09f6272c1f683e3143223140448a1b017201a40528b4884cb158448d84fb0942123422582651446102c229845d143e286408f8069078a14dc61287370ed61bfc35c8c88881713ec2b082651446102c51386030cc233d2205c91b0896128464087370ed61bfc35c840b08a6117450f8a19023e01a41e285371911102e48d84a119021ccc3ba877319c6282424689f70bd633f44b081530c0e1cdc3b586b90dfe1cec39e875f0e4e12bc31484b10c4214d42058a1919fe192c66283b3192d192e160853519c628240a98719037e33a432585b68e3314d425780d1034212045b98a1d0b1a16da205c44b00d20f1419b8311084e10fc0af83fd023e287a132c265144e19bc31584ad0c061d9a132c66f1236112c31482651412336c229845d143e28641fc811f08160e8c1d683b9143a286c1af849f0aee0e041c382f3013e313a205c11f07f2112c24684a1184a312c39987350eea1dc4393871908d61034205836b0baa286c2bb82a099b719bc67b46e18c0e17262f5861e84cb18a4337891b0896123425884a1058a0ac42ff8141064e1ad435c87750ed61dcc39b8655184a16241d18265037e231465d87eb0aee28642a485c88ac31584301866108c233d22b0c6e1144e336c51084a90ac206c413a4cdb8dc2288c27d8cdb04e933fe25784a50c9e194421085890b1a11ac50e835501c60c541d04ce38c52129416285ff0c9d336e67e8961028e123431484610346338c66d8a1900fa05ea67ec48d0d1318a41638689083a106c5bb4cdb894a11241e2853709661ccc39b87750ed61dcc37f864f084a0cdc02f8c348dc3118427d866f0dc2288425484990ac2131c67281b112c2336c46246e189f61b8467dc265118933e65048cf78c0e33d665a861e8dc319bc3708a190a9233ce67789f699e3181c3114cef8bd60dfa370c48d094211243f58067078e1cdc3b586ff13ee19bc23087fd100217ac654861f06fe180429a86e1198e0ce265dccbb118933b60528b8899d7183c256858905b2197a5b9c4af062a))) (q (ReplayFast.packedGroup 6 0x35f407181990302044c0124cb38b12163451386478cc218ac219c6030cad0cbe5118a1f091212cc3998c6301e21184197864712c10cbe0788751185628220ecc0f1196201ec65b4193828e01ec0bd416f943e31cc50c8a210886288c1e28489096a1cd46288cb3023a339c17a8a1b081a1754078816702de05b465887390eb61cdc37787330e361ff44008a25199a289c6d58961034634d41af8d55065e038c21981930c52338c3268a0913ee17e40ec81270e510cbe1e2832e9aab03c43fe88010b12355407183a1063a1ca409389f69a6b288450c8a23078a0fd450e80071a6a0cbe19785b69b57333467e8a26996703c46588cb300f606f4037807502d628945108c731432288c1e28a1f0886122425a87330e361ff44008dab1afb28846398a1914460f1450f8443091212d4399871b0e1a1ff44008a1d062634d41ca80bd1af932de0788da7185632da6d5c0e31afb35543944cb381e2369c659814701ce06f2659c0f1143e288422188c5034625845118c7314320f1424484b50e66318c6d38139029632cc0c64ceb8a8e13e20c5c313017e062c67584291af936a61af83a09b4f11840bc4da58a3a0a7a6d1cbe3177e080c5db4da1887a05ea6cfc7130e7136760a3817a9b2f109c1c84d79874e346a639ca21143e32c4078807f0912110c2a784b70e6a3144639811d081a339c2ea82f3190133e61618d1499d733e45138395031633ac0a18a089aa715a46624cf98b1a0e542138722998b14d42dc4cbb85e6339a639cd5318ad246e2d385a10bb51ffe2ad85868eb3029417a869a81e303c43ac87758dbe2892078c0f1143e28943ba8cb10cde152c2f4837e8ff710e41d0477581e2287c512849d123631cc4628a2114460f2c68c87370e6a112c2f487750d56286c5b18a1900ca365a355c0a51af103c65108a250ff6246c08f848d18e623143ac8cb10cde152c66286ab0e6e346410f83a3076a286465d8a1d08ba15dc24f831518860d7c1c38353017a027c02f80f08ff7246c08f8a21089631cc4628a2307961a5405180a11236112c08f848d18e6231468c873518a2339c179840d0baa1cdc6358cb103fa1ffc3fd8d9d143201940af815d028204ec09f8cf90565367648d8cb11902161402f8a090282057a6cdc47f0c893666389877b0ca51b0617a848f0d82339a6cbc6ef18d635826cac2c70ecd364e2ea840c8d6712940a085ff0d661df43264d91871e27243264d65827a02fc0af8c6b1ac9363e21e819a9af70c4c05f8d7b1ac91a36346840c9af71bbc19b4d6386720cdc2038c869aa7117421d843d06a2354c310475998e6231448d8d7b07461d646b18a1900ca113451281bf097e130c1f183db1436287405284930d360bcc17a8a1f1b1b17a45af4d8b823a104a6b7c47f0711358e3ac8d7b18e60f9c0df4d3d807a020a5a3c62b168d1d6669e8a251af6358c26184c5097e32c43ac8a1f190a17a45af804706fe153c2a3830a8eb331cc4628d3d1436358c05284931af6131448d811f0eb233143618186998b246c2238697198a10323accd631236047c2238c73118a34f450d80a5144632c429a854f143201946bc87589a7b28946bd8d630986131425f8d3d143e17a45af8d6d86f60a8269ec91b1ac634f46bd83df14320f3c50e83130946113463988c500ca0fe46b685f90c0e28240a08d6e9adb358c248891b1a7a35ec1ef8a1918e6231403284c3098a35b45114d8980a6020a6c3c017025d35b6226861f0c46175429a8d6d0819357638986ce99171c642424433895e10cc6718a090c0e054c310843f0a6a322a219c4331ab935f6313862b1afa289a65ec5d519793616206815f0baa109c6c0837e9b0718846c0c535066d35fe2a7837e9afb16343264d7b9ac6353c51246fb8e361bea6bcc4930b86061a6bbc2d703e935d62e9856f0c89174e305827b0ba535ce234864c80f301e4180834e9ae3318c65f475d889e1d726b7cc6702bd35b662887589ad700e40414d69806e0e0a6b3c3390d7b1af4204411b829e046a6b2c6cd0315358e63981be9ac3114c64285e9023a2d7c0af82f3084e0cca6afc315073535766aa81a09ab732a438c86409aa717546a9436386c60e0a6acc3130721355e01e83089aab0b7416b8a2719c628226a9c2f30811354622c867b099d353e24c8d488e8705543a14d4d88b231e26a5c4590cf6131a6a4c4590ce2131a6a3c0d50739351609e872298a7314c2044d43891a12dc6a0c73318c61c8a29cc5390e4534fe3a084b69a7b047c50f849b0ee934ee6738d3998a21cd425b4d3785ea339c1b887090e3934d62c68d2f144d34ce6738c510e6a12d263bc48f05ea31dc673470b8e161df2698c14d004934be16e8ca2823709e408d4d2d8a320c2a695c35f073134a631482c316ed349e25a8c53081934960a6811a9a4709dc14a42bf857e1bb267fc493023e327c17a8cfe9a43183c32c4d1f8a1e0c2a68ec5b1071d1a36346815e83eb07cc15641d983ea076268dc357071d34662468d12985730ac65f862b144d345e5af8b65025a0c2a618cc31014d1dd6229811d0eea2d9267fc68d19cd33e60f586e8990311742a7835108721882639c25f196131be2c6838e989f143c1834c4b8582328a618c68b0d3d3096303862093870c541a647eb856230923bac5ef13ed1dc601c803d08251db60aa876b80b2) (q (ReplayFast.packedGroup 6 0x19cc1bf82a10a160a8431586030c82195c24f87fe814703c400485a50b5e04ec30380a3059a054c15686f9185a1bac34846f98df2204c467c5eb122d204e0a98607059a0ab4348c6730d211be639a8c5102a6181c16682ad0ce6124408f840d0baa1a461bf861f0567117429582a10a1608542a840a381e204ec159892512d61bac09e811f0cc6294430386730922187c22e8a2b1b2a1b2c3668c5118d6339c4df815f0146372a159c0f10cc61244616873518a20acc206811f1b9e2412159c60701e2198c33985d506fe187c29a845d0566241467e892a856730b42ea87390eb61ccc63182a10ad21a4415989628d23354c159c3c50b7104ee09d81a90566249434886eb8bd62802348ca130282047c0ae8a51119e124467187770ef21dec2e18c6b0eb6061c0af80ef17010ace0ae8491185a1ccc39a871b18a20acc206811f0d210ace61687330e3605742ea82b30d232464671892a865f142c1bf42b3985a1ce43ad815d0ce60acc46183cb144d0ca62b48cc506fd0ace616873518a2124408f8ce70e721d6c39b8c6b0e6612841fc8141194e327c0af84fb13ee0dfc19482a10a6a0f2c197415d85aa328a09dc2610371028e405880d05420dfc285854113ee1c64515864105ea127c51b40a181c60e82004ca49125237442d28dd3149e03c414b811f0922270439a87370b8631443778c6b081a339c2ea82e90a0a25bc0d4881311a60f2c6eb815d02be04ec09f81870146029405080090d221be437582f7056614dc6b14dd780c6019427d8585145d374e6e885a5149e047c24880f113821cd439b8c5118d610342ea8dd3142e234c0a08ca70e56057c27d806513ee28ba6eac4fb13ee282a194c8d50652231a6e9c1a912dd0ca62ff83290c1937460c48dc90371373e344892a9b9b1a2452b4dcb80d213ea6e4c26101e1371e6ae83949b8b19dc2f585c18b820a826e1c2730371370633b862b0b22180c2dd86569b0b1cd439b8c510dde31ac6c24dbf98a231ac399815f19ce0cac6c04dbd985a35c439945c18b820dfa6ddc2f1090936de2cd865c972f2e5c25b4dad8e7e1abc07b4d978cfa1d126c0c489096935663b08c2c9a5305f43294ccb8bfe34a22adc62b0c06195c66686230c86179c2ee85250ab517de334860f196e17dc6654d539b2a28c2686c2d30b56197265bc6070cd2288c16786230cb219742f68cb38a4a2dd2615c6590cba288c31186330c62149428684f8982f057c0328a2e972f0b0c3998c631a292e1e2ea8b818ce6289e1bf8d530541156e2ad84f8944b0b4c32c4a238cd2332a50fc1530342093c1564a1d8a9e188a50dc0bf01e5286605f8a42941302fc39149f780be056c65d8c8092c3050409e88c30352257a2d2c5a51246112c52245a5888e110c492459f8b4a167c27c47758a2a0c2a0b7c025030203640cc40f181e21dd40b74321864210fa462c1431a51200605f8d58831717fc215877881e303c46d6818a8ffb365c3914711863a038462e418b82de289424c80f1034e25840d888c508b6287c0c586b90cea286434c84c7143602e41ed80a505ea28745c980bf06122e040058d0c83171c4408e80f102de287c24881a712c206c44628a231b76062c50d80a5030e1afc63180b9144a099422d8c2b1412181c678861f0a9e36da0c5c16f144a1264078845b098e0e8c24887fd100230e41e78a19143a11140c58717081a1754150856f8af615ba388cdbb1446287c078816f036223143888a1b017202945c380f102de28941328a1f13ee06c44628a1b014a02e40d3896108b617ac67786e11b662e5c2a7854705be289c2038307058e305a388c16f144a1264078845b098e069c4b081b1118a30e41e78a19143a111405f871083172894078816f034e25840d888c518c61c3438d818a8e230c4c0b7849901e2116c26383a319660e5438887150dde1b4c6158cb71412017c6c08cf09b7705bc3388a249b7310a43264db79436287c50c82f5172636d628c83068a9b15341f383529b67199c6654db1829605ea6d7c315073105be078816f1b5b289445d89f68adf187c30086050ade36ae38c863c9adf2d6c25c4d5586ae1bb269cc043061133ee21e817698e7152c6774c37808614641864b6b817e063a510c3131a3507665b5833682df05bc6398a2103b230dc5124cb18912110c1dc82f51a6530de08e8a19143e12242218cb10baa179c2068c510e6a12d41d683b9143a286c2bb849f186e011c1864cb18cde32c4663c54b06fd32d669c840c8e7b0c3428a83868813068406bc0d701ba00920ecca1f18e6286465a8a1b05ea28842448443077212d439a8c510812175439b86ef03b21cf40784cb582de31cc50c8a21198e28940b781d91442287c2448443096a1ccc38d8cb5093e15dc078866f0ea218f4504862b19c6289a663c3c719f507660b78c731432288450f8443185a1cdc37781d9118a0f1c6638a2499e735bc3224cc781e211843378d5519e60bcc17a8cc7143615dc61b8a1d06260cdc02f806709f6152c6becda7087a188a61bc3d1186d33ce337833919e6019c2a584fa9aab19bc29a8cf29a6b1994301862283b3287c616873318c603c40d1896103b22892197c5690b7105be0788461144a05bc5108c731432288c50f848908861ff440084b30e6a3144197811d081a17546588dab12c2051c0bd806f0072) (ReplayFast.packedGroup 6 0x4ee19281b502750c9624c8681035a11646a58a1913ee1b1c2ea8ca906fe36cc2a185bf1032206c6d5416181e20c940b083358d02111c08f84590dee181c34c85d50e8a188c29a854b09f60cd4455896512c6018c1de86c0866b111c08f8491027a1b1c205868c82c31294223811f09220fe422c81610baa103438b833512be22ac0a085ff19d21a3430684fb00be0194188854d12c50cd608f8491088e103438b8c630d8e32fc46141618d02116434c80b902c2257c4558965014a0dfc2a5854909f602241588063168905863408160864b0c9434389710f8a1f1c2fb43258d0211643ff8a568147111c08f81ad036a1244468896d027a294c33c80a31b2a1b2c36685c318d6061c0af80a500ca28e461c8a2c8147028c5294287801203c429c8325050e0cd4493453d8c0e365a13ac2750e650cd646784910b4a249419a89190cc624ac15085750ada15dc48f8c2d0e6a31442e1873309420fe429e8ce7030e0dac31486ec8a7b1eac3d4811d122e0a4413d84f90a7a0dfa19ac8cf065624ac24882a10ad215dc48f8c2d0e661cd463185c30e0a32fc48281a9114602e41e080a506f20ddc17a8357123a061c490840707ae2e52195c7a90f56370217cc7611b010a1e19285390b4a03c419582870d1e047c2d284910c0e365c51586eb101620341bf85350a9614f42a184fb0e3201a46558a3705ea339c38e871f0e020be464383348d1f16943474137893e15dc1c04133826e003c099468f8c0e365c08f84911b8606a46e288c1141e27e2143c2871426050434782b1140231cc27d468f9016203408f84910d1e17541bf85490a7a150c515871919fe32ac51b4287850e03c2373c3c1014a1a522adc11f0e550a1e08f84911b8606a4143814112c21fdc3fc8a0f0df2282c2ea85e71b2e10343028c510e321cd425a83c10dce2832143c11f09220a1c50786f90baa1a34031855a8df30dfc2a585490a7a150c27d8a0b100a200c38c806319561fac1e08a28850f0a1c2f588c0850f230c3c3878506fe152c29e854309f61c641588cab0922327c6358737096a232467f83a7118e0a1c465432b90120c9429c85a5001203c4526832b142a047c248880f03521be446884b5141e0ed41e08a2d147e28e4408c0e31885203e526832b142a047c248896d102204f4303861f08ba28b46ca86cb0d9a318c6df432b823e12441958cbf12da06a44688a0f145a203c408c5eb1405203e408880f06fe151429f854f0e3213ec03187eb07820db451c432b8282047c24886cb0d9a318c6288c6b0e66339c2068c9f02be12d42ea82b106560dfc27d854f145920260788009064a202446a880d1016370452848d581e200242d28539064a202408f8491144e06a40ae88d5141e28c42a48ca106fd289e07883250012370c4044a1992e21f143e38dc0901329541708ca2864b14e400480f1101224a42d28a53064a285c527811f0922181c6cb8a2f141e09cc4694a0f80ca087c1e38d84864b293c25285ff0282047c2488325193e0ac42ad432587f21ad435b8c6b0c1a314439b831119ce12d417983a3064a28bc409c45d0a920d32404c8091251165630186590b2a1972404c539001203c46e9811f0b4a12443038a531b2e293c40a881714ae28bc16786590cba18c42cc863f14820dfc1d685d51a4d156e13884fa8a7303c433980f1001219f4529400981e200242ad8923149214e4508867919a61bda29cc1ad12d204f440388090a72332c525455b81e200240d681b50ab6283c409867908b21b8448b48138cf2204c22c86e112b9204e33c88130cf2116437088c0941f283c49445f78cda183c16786590c6211642fb4a0f81e200240d6896f0ab606d4469867f10271b1c2ea86f788b21b22363c13d088e047c248868d081a1c5c38f8c630d8e1bdc39146878cfe04f4223811f09221164303861f0c461754286868d081a1c5c38f8c630d8e1d9c3918a57030e0b0407486590cba1e143c38cb28ab706b4409855b12322414343892b118b17fc46249bf888a34da343c8130ab61eac3d485388ab706b40da85af014604ec4af8447023e12642488d490746338c3bb877b18a21d6c5c3840c8277111c08f86790932124409e855b0d0e04ec505806502be31ac3668d948d0f04f4223811f092217fc65f82c90d962ddc6288627192210322adcccb1185028e0d680a30f8a1f1c4b885398cf212642ad413b827a115c26389bf07aa061c09d8a0e8147028c4fb413b817e14e2051c13d088e047c33c8499092206d422c8d490276028c6618a3d030e1c9c17a86bf1462318c1ea8a190e4504ee651813b058217540c68687081927de33c8499036a1e143c388d50ab711642ad4813902624a23ffc447023e124430187ff1b26187a409c1ad036a204c33f896f02c31164223811f092204f446989f7030e1afc3618c6318d61a5c65f816102be103403180650baa37524fbc8d3027a02944df8cbf14761b3461c8c6b182d26fe66084971872131c50583cf00ca3594507481394ae1164223811f092206b43ff840d0baa36ca3ffc71718c60ace4b78cf9142d028e24b8c39098e28c41e780651aca290a004c0f10012028c3398a45091a16942d784b70e661c6c3ff8a4b1026181c67e896919a60b340a9837f0c3e0acc15648139496338c50847ff99a604ea348c0410169142e28582a08277)))) (q (q (ReplayFast.packedGroup 6 0x18a460b4b0585a6328a580c67315ff17ac1504afb80f61542579c44f092a2d7a571c2f105de0f7406a839a953319fc22c8497099526ae1f089aa8c6b18d42424a8d842e078a4efc3eb1355276e163864f085206324e1c4ad07fe0bbc480c60f120126d61638b6a93670f4409b486f8746204c09b886f074e0ee4431486f90de0eb4430413785da0bc409b49ab85da0bbc03e845f069d204e17682ef1025263e23086e09313086465c498588a6104a4abc46107fe0bbc3038901829610fa17cc2f9031922f60a982ac8e8317ac2308ccc8df308bc1504367908e0bd442740cb81960d9c1cd45978cca10ca2c9c3130926113417a811f19ce31dc38b870d0df10f5e1eb89c28a0f125420943358a8233aa196c9c10e82338a172c77f0ca10b8e021851506590b862cb859309f10a760f982aa81ff03fc1708a8c81ff0b8c0788b1505c603c415c80ff058e0b041728b3b04c6097417184ab095e0a7411e898912ae26144c5858d164e22f459a40ff866a0ae407f82e5846e0a7658882e5166503fe12e8261058212b459d89011356269c1da898f01fe0b9428340ff84c60974256823b165a2cac592829d13be08141038af301fe2cba4d3c2c311c5263e69b823b162124061608b3b095a12bc4c4898e8a0f0b8c4808506917b08140ff820715f62c8421b8b408a0f12ac5848b29166e141c4ed88bc8a0f08140ff82070a0d262648082e516260a745874901966e0a7459443358572098416084ab095a12a42578989136a240419a8ae3153202fc59d8241046e2c1a4c4c263058212ac25484af058e26cc4d382c50b1a262459d8243046e2cc2546c2e301e11b9610c81e28a0f2c8c57f84371685010602081e2886f144410d803b03c50b8e12c8257198a10dc1228b0504b2095c6628437048e08e45888b1b03a2096412b825b163e2a341188cc5045e12a425686830bd61b9436b8b01163a2c3428382e2886f10dc12b82591a4910de12b825b086a12b425484371a520ab4154827b03f2072c58f8a8d0d0635246174b1f963e095c66540ff895612a41a580ff07e9356629581fa9aa71a0c30f4d49895a12bc42f82c70f9d34de05f8b049a5312b42578d29058a34c6161899e9a5312b42578983058e2a12693c55703890b8e01681d48237048408d42e185c20b8c58f4b3b886a10dc1564b1596760b9458a455380720212028c55300a134966628b149a3b11245504cff92b20b1c4f74ccb895212bc12c81bc809f013c67f4a8d88ee12b4254846d19961a0a028c05119fd26ae25584ad095e2a344d582c513092a3625584ad058e0b0c5464cff8a46070a2b9c57309f1025604a80e499ef12340c34ce98e66334a5c0c5ef1701334e2218d80999717ac3224cc5895212bc0de49db817e276a661c45b0995330623086228dd70b443754cb58ce61722655c45b036231e2654c313075a0e42438c87310e20092493c45b036605da375c1a90dd503ee01b80fb124d021e02a8169010d3286229849d1b19322e24f8c8a993f0d24287803d06192e06230812b16d22e0420b4a1b8756286a626c40d189a30ca04dc11301360092648c44903d9321e49d8b63127931be20c842718b312d43b0818c982f0ecc2c68c170c9a106c21284b51b3e0e3a60bc77b0efa1c4c5ad838f083212d25cac58d0e5617fc6cc4b8788920f140b04b818c0e052c5a2c62102f2295601e850f06920c2a526c75b0e7110e624e849f053d041e21c842f020d290e28a85190541041e1a8834d020e0fca043c039010d28fe14a8a37822a0a0a518c26d035e0022516c4431a4d28ae357873e945306940cd42f988860be2513c0a501f128661e784c6941f06cc4894a0d803a04d2505cb5f0269280e01f813493ef125422784ca92db011c01249678726259623184b492c7122c25a40c985aa03224b0c48b077e12d2495c043124f025405b4925808a012420949218d9e1c4c36684a7017e0c4c21584650721247e35586ca88d311a41c7491d985e190a46ac2c91a5232fa0f4c45103d1233e01f80430825032640780c91197203c0cf819d02a23162390c6090cb9196e32c87210cb5232622584b6918f0ecc0b0468f83521a3a461c62902c122ae6ac8d149147338c4d848198ec2344a407c17f029a066a404c489196920160bf8d249007127c3ffc5810c851fe622186e68fef00dc05b47a986ae0e4a3c2c5790c851d6623f865a8e8b0544698472b87760d5c1898c6e8df30eec1ab8d1d1a6d1bae068819c8bef19b42fb468f85a21a1e068819e8bef17dc265842f08622de22fbc47508e60b546c785a585aa19622bbc2d1033d15d622b83e9099d15b608f8b9e8a9b115c1f384ce8a970c4467b44ed89da161a2a1cdc7032114e62c4850b85a61972205c43109950cd616189b48657011c14f432580ca3592143c5290a4e10fa13ac3bb0d810596286850a82c309d425a413b85ea339a051c3cb0971002607880090146098c52340a3801203c42488287036a06b4051892711462414494832b125604ec35c891d088a126425383f9028632fc2ff86cd08560c4c49083db1a9104ee48c868108b21bdc30386990baa1d14311891f123a14d42a582f5077a111427d81651acd028e0788287035a06d400480a302c20cd435c84990d02111c0d681b5092211646a5869907460f6c09d88ab12c625944b380650eb1) (q (ReplayFast.packedGroup 6 0xb341734321859e183c33484531855046608c832088c7122c1e084b888331d5c3af870d16b612e40f6846308320e3a71ac4a309163552719c113025d195e1e386569c03183c32f4393872a0e4c2128d729637034c58d81ab08e211d41cd843b03310f661da8e010e660f62657c0bf0e461b3c3568cae9aa3051c0d3819e99370fb46a8406b993605fc0354e3188b2199c265424f8296181c1274e2f8c5619842d584329c230384708482f905e38b60a582518c0e2ca2127cc4312ca093c12882ac9baf2dd46eb4e1f8a8a14fc5ba4e018e1a318c70043d9897207b42318e1e831f0f64399818e9c570cd43114b1b83562c6a09dc4450275102e22f840a9ac312746b04d63889a358a626c491189924861d889208b2b19942ca468d888e1a3234dc3a50d35164e1d485928cd7180c33547fb8ff619721c8c2c7017e0ed41c84e298a7e186a1c8c9b518de0e42713c4250ca938961b085669c4717a45b14cc588a63312710c54f06a1331633985e90d91276e38d8c630c52276a5bbc14316ed063e05f83b51c3607b42318419031e35746624e1f883a1c5605f87150725189632c82c1017e0ed4312841d0832150a70bcd711c2d387664f803d061a14643104c91878e324270dc3b509720f6439945a98b520e822cdc59b0b2d386630286229c2f1ccc25c47618ec212e2636c53f0c45194e636815e873b16ac1ce44698ca610942344e1580be3202709cc4304922592708c35f1685058e031816296ef17fc5bb4e0f88a62da26b7cd6f0ef91fae03487ea82c70ac40b143d998c62daa067c3d9019d032e1ec80ca9b770ffc6dd4e0b879607b2552ce0b11ca0f2c5524e0d87120e141af83f4853b052c14e4e0b878e0f144774b31839a2cc2704c8f1117623aa1e9c07118ad0e7606a83d306be0e72703c5810c89381620184010505380e1e583b515150c161828412967716241888da881b7036c59d4e01817e282421383949bff16ac4b24db180ce0cda4b2c35f079a36ba32bc06501ed0e463678c630e261ccc4b283908c4b195c32c8589058218940c749678c1e0b3c32e47fd86ae02fc3fe46258d9e318c389873312cd09d66d8862500be047413a4d998b1a366468d4b2788762c9c023834e9bfb18a44e44ab9877e2ae26d0c42f1b4137ee0a2812102e9345668a89d89bf3047c2064df7823e29a26fac011004204ba6f9c11f196137c61b589c8953f0f141df8a9e9bdf145414f4ded878a07b26f5c42d073534b62098d2d16c935e61898c910e661c346bc4dd9893e02c42c08dd897872d645dd82011785012e22f8129009537a60e681cb055d379e52685b6873f17d42c740cf862a0e7a036c06d02aa033a647c5f5191d379623986589bc706145c5403f807e04c238ac7150da61c8a6f0c18502bd377e05282f50e4d1cf639e83829bbb01d409381729b1b36340c74ddb89c600926ecc35f07a60e1a467c3d51515142628481d480970c043b888cf124a012a510c3a51441375e57a8d8e83e707cc30782d9055934ae02f8174963b125c1e78b1d1a5537561e784c89ba70fa42994dd188b613226e7c17b02ee0ab40fb8552872f0e5c21f471f8d5e1c7a6e5c3bb1991370e08e82949b83115c1ea84c69b7f0eac6234db787560e42400c3bd06ae20022c7c44f0b1d36ce22b831507aa0d3a018c2ef006136ae35480f69b4b2c9c021834e93770ef44dd4d9f889e233c2764d938b12346a6c7c60f05b2197a6c6cc6501e9361612a80f08b3f167c32b4b2d894e0d5c05f83ab165a1c8c20f8d818e061b2a6b3c3dd0a65359630782d90cb9357e1ab89c89a9317c42be86449a670b1c5654d29823207ea31ac4f309de0bc431a4d2582960ab2690c2ad054a182c140404980923692183ca43060d347e02281e499f7075c14a4a3f947e0a3a675c1150501332e308860b185d0176070805c89db113c2c78d2d0a0d0de627084ec86eb0dd4231837886830d0468f4cc5817e0e424d3c2c7134d32a63368ca5859e3482020c51b045a01020a7c2a5055a053c1404c77827a2822639c60f0cb9314e28d81e4988b1b3465f4b43863a0e825a0c31316592cee07080248cd719ac1698db695730e9c55c40cb862a032a59bc3b905ea314c25a4b358b56197c23f839d07420c541fb4b338782258a598c1c9051923e61dc88f8882311442084b2f827a324a596c357017e1c8c6ae839086330bbc1ff843e819f033c0fb8318965710bc67d4b29839a072c155431986320172593c353069e143c14f49c987f2123c38146bd8d7a0cc23d4c58d0ca627243d441f585b2183c0a581f4964b0a5414685d105051f3606d8c448f971f2c3e6802496471f843f28024881705240388174833b06740cf847508152c8606a83d91abd2c7e0a982d7033d2c7621684c8873f03542d5839e96370f74264842d08620e6c24081988277123c09d4275888a09d2360c4450d8128b62228c768e5f19943974693891228b203cc45100f10fee3378c7286bb0fec349410f87f6043a175c2eb06b91ac617586b0961312b45844a19892e2862514c14714511bde33f86f6962b11646d94b13888612246994507889e141a507c45b141d17de0d685f69623114465249278296249a234c58d08d219424fbc1b313ed2c3e1d68313071d01ae0d1814702f61d2c0354b0d86ae32a2584c3ff05de1184301843e960f) (ReplayFast.packedGroup 6 0x10344c5813d01d61bf40328a8701de2a5c2468d190e661cd463185c30e4603a432b8187152204742288b65093a2a6a077c8e1107624e437e8065150e017c075840d131617542698a8919b603bc61c44d3907624e405283731522047c22387270cae0bcc35f8db301562a2a1b9c0a5092620ec49c813d15e6163c179811d0d5630cc36586c509a61c8c3848a8b017a0dcc1aa8c3c8dfb03ac206898b107624e409e85d511c22c345488d6b1512124c0528d7f15e6163c179811d0d5630cc36586fd0d6e1b14269872302be1c2454580bd089a0dcc4dd8a8706aa30ea6bfc8e11ad62a24075883b12722a5c68c873f0d5e289a6b5c8e1081a262c0758b0d152220ec49c813d0baa2d8c543844d1ad6057c08e8e7c9ad72384206898b01d62c3454885d516c620ec49c813d0d6a31ac631873714121c8c68c8a8b017a2a5c62e83cf0b1e0c746b58006961b20ec49c813d0922047c223815f0d6a1adc6358c630b86314439b8a090cae30cc6738d191516027c54482f3152e0d7c076c497079e0e0a075c40d131620ec49c813d0baa23840768b0d1522047c223815f0d6a1adc63185c30e4603ac32b4b0d91c2175420683a310762c3454b844f092a132426380ef8cfe06da076c83b127204f403280ef01da2a1c39186cb0b86195c5488b0d16c62a5c5448dfd0b1d195e248811f030d103632b83a3081a23845408a9b1afe2a5c24c81ad0cf213326bfc0e31c051b0622c81ad0cfe133a32bc657152236dc54b8d7f150206b46e78a87107624e408f85d50cfe39dc1bf84970a6a1b045444dcf88ae36fa6bfcdb7152e1754470883b127201940318a8713ba2a0433f8d7e9b6f39d432bc40d017a39ec0718656961b0f1c1e08e708caf20ec49c8a970baa23845458e031b9e346439f86af161a2a245b18657150d2c3641d89391a321cfc35787350e0a1ccc38680a506ae33cc6db8b0d01e60bcc1888a8700be11441a74e7d8baa383a73dc44f1b7e2a0273cc1ad122536fe0d68913153526ee41d893906220c54543844d1375134e36287090d861bbc41d893919e62a245b18a87089a01941d884d299e7124c0528dbe881b103454081ad19e639de33f8e7388b2132a679c1ad0baa11d40cc867f195910367398a9111c22a5c679840c9ceb2a44206c83b1272047c246844b096a1cd42508a81081a2852739ca9711c233cc41d8939091a112c25a873718d61bbc2ea8cd715122d8c54380651ac22a6a66bc83b1272123422584b50e6a170c6198cd7153539c65448b63150d39be0928b648d4706c436f468b985e2bfa062c68b0d460312679ccf3078e2a1a69cc46100d520f619182f5077a2e2469c8bde90772a0441d883d1536297450a8461196a2c043028601185d01d603a8178992b17bc64a4cf38782380c6218a88881b31442068ce70baa33ca6fec11d1865379602f8da69a3f02ac35f491b85a61184615459f9236191a17ec45d0c06288c31185ed0bbe387c2cf40af890211d41f082fd015e0e0a679c5c305e6061c54d809f18e605745448a9d06d637f2639c49f0b0233ca0cdc1470335146e28d8d1e8a4710fc19f817a854b180c6f28e30839707340e582a4800b148c2ac80048cbf0b74071865f08fe120c1d0843b03413156167824318e5271603f8c5492bf05140908762919b2c2442f47c5920a257433989c50c5625c43e28cc512bd17d62fa849d0cf20e7c3ae8af305421904096851506f618bc18589cb0b0d1f164ae87c70f8a338c3be8b5b138223344b54e6d81d2057a6e7c3f316c60fd2194c67306522c021b8c40105010cc61b885b1066124060a58dce8d77051c0cc468d895a240230dc1490ed5183618984a3089a0fe408f84910d1a057c2ea86b50d76183438085f919ba14d430d47538a6a1d4a186c527050e0cec229830c8067154430380329cd7114c24e8e4e9cd306040cc4e67801e0a0a2a1c313076202fc2a14e658cc210ca724c1a71c91398e386871b1a363986212864c9cbf181c1544e5d82960aa26eac4971ba9396e1df84b891d71d4468780390269233622c867f09322c042f58e351c9d10be47582571199026e16581a51452067c04d8241085e0ab26edcddb033d30ae3348c2a9cb302245aa4e578af219bc57f4d518eee193a0cdc1a708b6066c6a84e55817a2c7a5a3c603168d18fe31f86310b2d066e04d819a9ca70b646514e519c6e1cca727c64106fe187c29387189a5b05240388c548ee31dc46964e4d892a1dc42764e358bda0cba63fc0ad016600924b1c15318fd0e9e1d389631c6a1cca63fc19b18fe0682725c6030cb9392622d84ce83a70adc15e8bc680a301440e94e4787420fc20e1c015001a0212002c1c3000a0712722c92b01f60d3a721c3e908ae131a720c2c917292c6e0bf81988ffb038c0df8b1e86c706cc66140ab8e1a318c3fe404b87ba2c6a018c07d08be126c17d81e907c2012c1a78123006202ac1b147a987521ea21b2c365074136661d48d989c7f163471b4d419a8212e267bc48d19ee170c39a84b898bf06ac62f40f588c628ac07a4b79834a051c334860316f1376e230809b82f605dc0298039013507960e48ddb03c938f601d851103c915de0a381a50aed38ee2e8827e9c73051c347419182860b0c0c84d1f8516347a19bc41d084e0cda64ac45519290be60a182f89c6f1c3438d83928ebf))) (q (ReplayFast.packedGroup 6 0xc820cec09b125202e4527844b11a6050424689c10e6a1cdc6288c6b119e13ec0ce8a49023e0e7c6fc874702be0bcc2ea8e15145d06760ce80f083d32da46918416833b026c49480b9149e2704399871b0bde114c5118320813707a44b780f10136285c05c8a4f033a30b4399871b19c62de452b409b81e207a44b78147102e205404d41e981e202e4527819d09121a2452b8817102a246a0d9c5230c4106766e488d30172293c0f4896f036628ec1e084630e6606740558a40833b02e45278dc911a607a44b781b31476118c3998a49056628bc22a83fd033a295c6b88a17029615320cecdc911a607a44b780b9149e06cc51d84630e66318c5248455056628bc18a83fd0d1a285c2d58143033a340439a85c3102e205439180bd07420d94238860918660bfc6c541b394920acc0d98a2e83d3133c52441b3836607a2159cdc911a602e45278c91056625bc267c0f1028e11540d281b302ed132e09584168643338c52b42b38172293c6e4848d102e20540c482b3037a132c1908dcc89971ccc6318817102a285c65f891b14ad0ace3998c63036611540ce8176836704ac50241198256134a05cc0f1017219fc0d681b5036625bc00488d312521d643ae868102320acc5174119889a1d1c19286b71482170c1e78a1a8173116405c84cb0cfe03c205cc0b91936116463c8a3b064603c433f8a5d0dba133c1ee82f5137604645f044cb91a6132c24b89bd14751a0608e811f140a2924336c5ef0b1d11a638d870d0b1a0edc23442b398720f545438a3a833b052c0a382b28173067450a80f10cda283c4698cdb0cda02e450786eb14750dce1d583728cdb374c66d845b07d201f40bd8b2702e50e4e1c98b6a854b19fc152419d833a03c22a6c6071a01067650a8cdb0cda15340ce8a390d8219fc1f480b912aa23420cec66d033a1a0422b891319b602e446986eb814a19fc5c546818dd6317a0cec66d0bee336c51e86c10cfe0f54519858d17de0b44124819c8a9b1a042a6466d88ae244c4948457122628844b7813d08ae244c66d8a57147619b42678a8107aa2a1e6578a409443115c4898a210cfe2a062ba88d29443115c4898cdb12de288408f8a5d8dba2922510c9db0d7e286e6198a3a942b1b7c51746eb88ea1baa4eecc3316961d1a3a9c1ad0ea625ba4e5c1530c0e35da3acc13d0eb2331449449bb9252294c5248a2f0b2629024c4c6df190a002248ccd1f18651d1e2268c8c823324646ab817280b7016c08c46bd888a0bd41d283130d791c7e38f8a26854b06cc16982a484172f041058bb089ab12741fe8ca10bd232141bf84d505da143c0238df5086a18143008e3309f21c643a346e5946e0a0c14a800f0dc90de64c4828e86db18b41b6837892db01f40398d2d02e605144b6492b8a1a24aa4c5c01b0046055c18c49398c06117470f86229257180c7258cb30cb118fe301863f1981246e301891a924310c457b469b85ea1a6a48cc047061124161bd877491c30ff465085e9190a0c041508e3303be10422a6c54d1396125400448cf8896058e0a081628ff732842f4849d1486356a3e2c01f0046060c6dd47599232050c4824753801206b43e2460d80ca18323a3c1df0c791216242862b0ac51bf622a8b5e8deb04540124215842a1d1a203c40717c11bc601d8a8c8c3f00f43ba407b80f630d2021c0431b65173e06b872882df051c6ee89c502f605dc1f8806f024205ba290c12b0b1d0e4e369877f0d9e1c4c05f858d07250cce199813a89b3034458f44c38c0e118467885210c3d0d7618983b107290ba6314865083d70ba428282f70de21bd411285d709b2173c1ae81ea884f3944669440f8c5a174a206cd73161d0e7e08f8ce6827f17ac58a4079950201e41368a14809b013409f815e86671c5c3868a2082b706d473b40f388a617bc51140eb892237e203cc07901d6238441d893901e62a5c246844b078e0f044e08a8715121cd46288df91522388c54d40f380f20e8c6a78a9a80f32a04199883b1272238403c8497081a0e7c545815b187203cc54380651cee06b4261898b027a282449087531af50e7e24b83cf01e6056e33c8a9a81e703ac470883b12721d742668a91035a1b1c4c54079866603ac41d893911c22a24052840f152201e4227815b0d7e1b1463186ad01e636fc05e898b06e61d9c6ca8a8b05822a7433685ab0eb21fea0adc15b186501e641d893911c203ac544840f15220ccc03c815b823a29741cf8a9a80f30ccc470883b1272019454384571b7e262c0ad8078881f047c2238c4c881b20ec49c844d150e19fc61c4373814a02ac3548a1a80f320ec49c88e100c6277402f8a8901d61b1c548833306e6029461986bf01562a2c1ea81cf1b660c5403c80b7081e2e120adc8e115120294249883b127203ac3638a91027a0ccc05e87230d961b3c2e187050d5a30cc079811d02b6141c179892b188e233c5c7433394ba03ac41d8939152e12342258d190e6a31446fc8a91081a2a242138333023a134a213c0eb107624e454b848d0896346439a8c511bf217bc548433381d620ec49c8a97091a112c68c873518a237e4548840d1512126c39b8c6b0dde23845b18a8700ca057c213833305e61aae2298b5e89a717bc707440d91c220ec49c8a971a3203ac246844b0e6a31446fc8cd7152103be00a80b681d720ec49c88e10baa) (q (ReplayFast.packedGroup 6 0x1f6473c888c80c30f8c015813700c2056c1ab8369002604bc01181310952128c00f83f9091e062c0d681b5016e1e0c08f83ab014a30cc5c286bf097e1bb431387c483170f8c015813708b2004c011801f0036244c59183e3005604dc030815b08b2244c2fb86c10a46123c1fc83570946047c4e487250eee1a5c09d818b112e227c41f858d058a17fc32a418b87ce21aa0adc357025e116425187bb0f4a17dc73c85230d821f0c3d789c9058a17fc6a8406187c600ac09b812f031601843da815b0f49062e3ec887302b706b454c406187c600ac09b812f02b6004c01181310cfe12a417883ff003e13a400d818b092e1a3c61c8e77010606b40c187830f8a1f743e8811f00c218ac03284850fce16345a9418b88b21f4c73c887882b719fc22c84a30026008c00f801b036a056c63c857508ea1f4c43888610eaa17dc1fc8447062620d40c5887a826f11643e787b10a4604bc418884f026e211c15f8793035631e215fc14110b61a3c42b83b708b2353c33883df0c1a211209bc12f109e0fe43d8811f09221164291802309e60a0c00981310946007c1b48357026e1e4c05b80a518662e0c15f86be826f06ac05cc6df10b500ae1f182ed005604dc65084991a9e19c41d183250f62213c05c87931c860fb4422859310ad02e61768ca1109e123c09e835701721c5431386290b12399442f43258dbe12641768ca1031212a40da87c50c4e18ac192835b085e124c05c435b86ae128c24789c901721b2c6ca87a2864b0d5c25187bb0f021f0c4e486cb136904de42d87c1026e0d5c2548325027a19fc0c484590952180c1ad898b08e6259c263858907461c543d04325803e008c0c4818307fe1b0431a848701721e8209bc12f0cfe06240da815b193615d4239835b0d821f0409b832486b7116425486031952262a192c88f1132164c436413786ae128c6ca86cb0d9e272438988890e56219205cc13d165900ae0c4802b10f2216c030c68f092e116425483ff0046007c27484e30cfe30e40c186350c06188c12e85508057062422c84a907c6128c1768ca10dbe12646a78671005601841f28c390f021e4c3ca842f027a113418983f90f8a18ac3d18d950d9a10ac3c585f91969018642381b50f2d00ae24c82ed1942062425483e30946004c011801f003602e43da8871027a0fe42238a090f8a1b2c366862709221b1c08f8c5118d61c0c1cf832502be0d6c0158060817319c409b8c390dba04f450486cd18d61a0434c80b90d411a066a783a3093212a409e8a090d9a31ac05f81890f8a189c31583950d0202e443643958da61dfc36787130b1a0b1c71383948dbb19c461c8137017e353c1d18499031212a43df87b306261f1431587c30b1a371c4da46c18c52227a352c3e3075a0e8c437881310d51a8617688891942225a1f3c3e710251a663478c3910d11a3e22c867b0d310fae1f58812831705040c58ce28ca318a42c686508d030bb44478ca1113d182617686088cf312b40ac82ed0026008c3158ca10cc21f143ec81310932047c0dd8b9e8c13224c65088848beb0fd400345e385b6328a097c2ed0026008c2838af30bde04ba267c4530c0e0c6217fc45305fd0f8e267884a826f0f8c09b44cb8bde115426544cf899e20922a6c21b1c79151e33482d505cd133e440854d099e1f542a3887d092217ac33186f711061a2443f44cf899e1536440829d804613cc14184f70bd62c0451f822f0539133e1308799095e004c00d860712ae133c3db845908ba21fc431808300ca0f1c00383f51b8a2202137c1a90ce61d7c137454785da328444045238c0e133e2578153063111b608e8750831b247c0c6442788f611dc21f41eb88da11bc14340c38932131a000c6a10d4a029c00080c280c301840f543298bd60ca220bc44d05ea029408f8726881f04ac4e3436586ca0bb4650436588a61fea137c6730bd62c0413682731c6a0dfc1b6826f06431b94180ccd119710a7633985eb16020dfc71a837883d30ecc2c68426833b06642408b72817703c405d818901360c0436f40bb8176026c14e832101e2283c0da819d13ea283c0da819d11820d945078499036a19e40f4819d02860e8c004844f0d721a641ed89f913f62d044fe4365836a283c0ce84990cf207a400484a9131232842f4804711c224141504321853a03c4180c09b141e1d4a14ec6df013502ee05d809a84a319c422c86e0833b06dc2fa8008817703c405d819c83d313343ae8008833b1b7c66280088177052c507849909520994338825112ae181c4c78cf119aa0a742a385410bb631d438c80bb0806077c32141258bc6103a064c67119c902e608f8746813707a440a8817013602e450b8929019225bc63d82c101e212343448a57140a183c3348cb71242259a064c0f10192098c52940c98172285c0a9868f11a6026c49489c1140a272c27d80630c0e0b3415681f70e7e1abc40b8815033a289c07b8a3b017a2c7c3948009001a049426940b98172293c064896f013624a4159c2c318f507a605c8a4e81930324502419d87960efc1d983c511a628ec52087e9145d03260ce80c9035203c2064c19d013624a40f480b9149e2704399871b019203c20f4c2b3025a07a4517845106020bfe2f7841683d30c8c22985ef03d10ace0ce809b1252292408f80b9149e329c27d826f01e1032640b88150192) (ReplayFast.packedGroup 6 0x7b6019860308ba19a407280e71b2e0bbc17680610036004c0f6808106a214d41f1818f02b616241da8897083216da0f6c45d1439063e019860301ca039c030802b07c6004c27980230036214c3de8669031e0b542d28e4b0906287c14181ed08ba07ec50e808083f7117441c82ed05de13a400d83510a9e1fcc0fd806316c22db41518b6683db00ac07280e70066214c1f180610f7a004c00d808310ce0ec403281ad8cd617d20c7c6690c0612b429c87db0f7a04f405f87230d9e1d6c389818f06ba219c22e853d0c46224429a83b70b6d063e3de87db027a20e44c582c3031d056e0198603095a0394030802b07c6328c32382c10b12056c42987bd0cc6057441c87db131605040c7c45d0a86219a0adc03301ca0f8c32385890cc218ac3018b050c4a2d1c3e74033835a056c138806100661f043da8b010b021eaa019c3e300560184072818f054a0ed422581ed0e661c6c67189db035a056c13882ed0026008c1ad84af057e32842f586731b8a0a740988cad052a00cc1bf8607059a084c15642bf81ce004c011801b107e148c229845d111a04c404182bf023e001c5aa867d07e90d6e3f287d30f8e0c962c08b0082b7216c15280610f62112c07283e3076a00ac0c782ed1942213c2448cd307221ccc3e7871b19c620c4291845d02b62112138c2a507c603941da848b00c209c43d88d130e661c6c015818f08960e443e7836901ce004c00d8ce31062148c4e5845d01021fbc1f78063000d09c615283e300560184072818f09160d5c58383b50c52128c13887bf1a261cd44e486a084e30da41f180e5054a0ed40158061031e039c009801b0cfa09c4663837f010215241f783250f4e1ecc0338b7a864b18a41ad427180c2039407381ad07c60a9433e83690056063c31485d50bde09c41f7832506b7112c1da8b3f074d0c9624587bb0f66110c59b427180c2039407382ed00260bbc00d845d0a920d441388080857f1f04032886a854b06b41f1802b00c203940c780e710a6224c5808673054a21d41d582bf1b8a224215fc3e309de13a42d7858d0b5a0fcc61042a58b02203214bc5ef16c50a060e98bcc836b02fc31483b7072906b60158829105601843d683e301ca00ac09b83b505da32844138d130e6a31442e1844b0cae03ac08f8c33013e1fd42ea8c731045063e3e18895076a112c1768d190e6a20b42e181b518661a5443d889f013e206c2f58c7281cb03940c781ad0f4609b440d41b585da047408f82ff111d00ce1ff82ef09d2138c656803306fd06b60158061031e09840d6815d0f4106b63c086690026008c0dc878b0a6210bc098856c831f039442f80610f6200ac429885b19460b0463d82dd0cf1056e17683ad031e328442d40e580c200ac1f182ed0c52039442987b10f26112c0ad87cf035a20c42ff82c5026e231c42b885b0d4a0fac650818f108906b6257885302a6148c267845d108a0eb40c7c84f08960bb408f869516261a4c04f83670baa216c63980f082b7018407287b10056056c42940e5836a063c0d680e50c92018401583e3002613bc01184e904c616b4130878f0f061e740a98523095e0ecc2c684cf08ba10bc09883f5023e2e9a0dac0e5065a063e015818e835b039401583e3026e36546318733031e112c25a83b30d4a09843ce418f84c21e6a0adc2c708961d9c63186d30e661dfc1f18651185a07b435286a081cb0184130878080c301840ad80e504ae1e1a072c15b04c6056c0d68b79005603941f1818f112222541db82c508d220a43ab83291125063e5bc8297031e227c14e882c835b00ac09b80e500c20f8c0da828101ca06d40d6802b00c204dc1f182a50f3633f43d142a599f21b4c3bf8ce31c362252140c7db0f061f9c1da818a836b056c12b806100560f8c0da8589101a1e1c1ec87c6836b056c30186690a1506b616182c50fcd056e1f1802b01ca01843c9815b0f9e051c4668853031f0ed409b818b9ade338a0adc8530586063a072c06108c200ac1f1801f0036056c3c9883112ae148c3e780e5037a34da0adc26300c2118401583e307fe0bbc0ad88910f3620e41db868d0a46062c44a87db05820e4a0adc06108c20f8c0098023003e006c0ad818b10761e3c1db81ad0f962de40d281471b3a067c420805f017a163471b8daa835b063c1ec82c70b1221040c8c6691c95062e27980230296255c30382a901fe0a020adc2c107c6004c011801f00360b2c3c7818f05a21f2a09bc48d09221822030c02b07c6098403040b9848e1962030c2ed10a6216c650884f0912018442289ab13be211c42b8357160e217c3a0882080c3214c176885b1942213c24480b918c61c6c09b80610f9d04de2308523028e20c467188cc8173214c1d68ce9109d018667c86891062052c466402b87c600ac03080b90f261a8c42d40b9826e1f3c0d380b8826f12a44ab883109460bb40c480bf03221b4c42d8ca10932353c3e2884f0746189c31583f90922217c235839506ae215c347884680c300ac33f836308ea125c03081370fa619fc1b184970952255c41a82a5118a21ea09bc02b0cfe0d8c23a8061141e12a44ab83e309460d5c09b82a50d822724365877702b633e441f415b8026008c00f801b0f96338c3f341378cfe27dc3ec867f13ee12a44ab8837054a2314447406185a228a2015c45907c600ac09b812f00c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d363998c630ea903f639280fd0321148e2178ce113e503f6230826301fa1d34217875f1c5a1d4c0d286850546148c01c872c8ebf2bc4549848d03160f2c57647598796062a3abc48d19fa2bbc54a83cb0ec233e23a6c0fd1c721d4a07ec263091a1d342178757034a1cac07e8a4714960f2c0c58a1081fb069419280fc8eaf1d5c339849f08c212344d689b10fae1f641e5818b12d2261c2c0814b19e2181c321842702ca14a438c475799fa095c525474d84da38e44b48cfd14951b5e33982cb0dad1b1e03e8afa843b118471689c30e9906463638191043a1d5c53e82d919462b0a3abc9c10e66318c67c89971a5e2b0a363c21d032212c439285a10b4e29f44cb82d712c6120c2d38a7d0b42265c0a982d70c0e37a453482ad03f22b0c2f5884f07dd169e1968ac48b4333f4562433594ea33f44bd421d928206463928263043a0cd430782d30cd206443498d0d0b42169c0e5802b0d8d0cd6392826306691d565498cf9135d13ee03c8cf913590cd63aa89c10e6e31ac10e82d30cd2180c3498d0d0056098421782571422201c467833509f51b1e3b78c550d8d1d5610e8b05129d08763aa821d04c210bc12b825d09f600245238a4b00c633f43528e55078f095c4b4421d843a1d5c1e38af08eaf0cb4508832515251d5612b89228ea72bc467e89ae8d571d4c4c38cfd1529170605e87288b4b17043554547891a2e5c48643c7864a292a0d4c88d0c0616942a38267127206a41e3842e843b087453a43c795b227c41e387ea8ea7123425b873318c61c6c67c88a2843b0874498474f893e16042f58645090609040d0474d859e11843348cb70d251b861e583b515c10e861d0802a8cb319cc2f58cad0dc10cd63348603032219642d385a10c620cd2392c72515591b8633986070dc237142f58b0106fe0ab422e8e3504291cae0a982cd0ccb181c1568241033d0cd63b783348b2b19942ca86928e4b095c51a4723989631ea14ec277053911966c884650d65141e163865083db113403481ec82eb116c0d3814702e90df6283837d0eb91c864978a6514d6298c6f98a688e2b37dc497470585de0bc41cc802a8a57123c29545e1893a18b42f0864085c3167401582e080230044010813116611bde2518d5e8dd728045038cfd12b91b7600b800b02691b5e23086c902961d441448e5e8d9b035c465437587760bd41ba421d865a296a07ec2d10d0a0a8c01c8673028e203c0cf813500a603f465085e906fe08741a485528d8f181c65682ac8d83181c156400d801a283235ec4610d910f8e1ab83e28d5719a4173420b8d56082c5de46ab8d562f540ff8bb88d57080c1038bb2872704f422583928d4b0f2c6d68c288d43050c2424699890611d43ff4281893e381a0e9c28103a60ae45e24697945211d42b546938c0615d432c43d382920f4a24dc49b0d551a362c0849f1c191a1e22c84c88d0306940a38ddb1a2118fe33486030aea28922c8c5910c7d19e631586610c85197632e8da68cbf05e432ec173028e06f232ac73508c50cc62808331038918fe22e86030cca341231ac15305ae102219ac33506fd18960d381470ec5172623085c8838b140401782f6811f023c10081c48c1b114c21f46098a2208642a845f78c6218cc57a87208beb002c6c345c184da06e22d9c30d0aa1168e287850d16bd15d63158a6f0c5615b612b809a8ad7069c661455d8c06116458a850d0c45155e2568e2d12ae155a2acc4f903f2053a2abc6310c6611ec256814b08c233c449c863f066a0a1c261437182a603440d0419b88060dc20cbc2d7033504060cb81010379150e1a18d568a7b00f46f7447988f20ff4237873d061114e60ee828e8a630f1c1e58ad48a5711144e6450b8a160f0c1df88f68a1723d41e58ad2899b0ef45b744bf954e0bd456141f183e215aa0e3c3cf037907162ac804f038e0712243c115026112162468d4088d719bc2e04271888609c21b2c66f06c911a624786bc873f111c1cf4431889e393220cc503061d03ae22380ea88272b8c015440d936600aa1f7c49f1ae90fae2268d6087cf0ffc31a43e3891e26fa1d8c4491bd90eb624a8d9e872b18142958cc08727123462c40f5878203d21c8c5a30acd0d8e6178ccb06bb07e4156435b823e24ca1a8c557066315743a7856a80071d243a680970dae349c00181d4860b126c18242bf97de2fac2d98bec854b16ac32f40c1811a030461842a388c206946ce40c389321334061845b036d0a765af828b082509c608f880882af051c0ab41fb876e0e4a0c7c18f175d07ce2c6840c83db14dc66e41ad893626120c7c4c5174d056e0d1814702b501ce0d1814700e5056e16e868682af068c34340e58766334c39b86ef0e6a1c14244844906260d5c17a83311af101860d184d880670194019845d108900ae015815b10b500ce17682ef00be0194710884480570f8c072818f076a00cc07380610056004c00d8157010606b43d9825d03d906b60fd80e501ce0184009801b02ae020c019866907c6063c1da802b09e6008c138866b05a607cc0d683f5050601944198c19182a0a64608427181ce004c00d808307c60ed413881ac83f7055c01986690c0613a427184310c4609740fd427180ca018c3f841fb8cd615420f6c7a700ce06b20abc0330cd2180c256806108ba0c640f680230036259c32e82d502ad) (q (ReplayFast.packedGroup 6 0x1efe3a281a08a5b14b421f47bd8e860aaa1b8c1a706e10fde042808908c2186a002c09700090e8617783a08697171c1a583f68f771eec298c3c10a611bc628b822f0de11eee3dd83bf11f10fde08483f68f7723f41e288f486e3051c1b843bb877623ea387c8a51276019c48a4611934a26c417a89a285970b2c173450789262aca1c7c3570b1a0ea41c744c38c521bdc3bb8506871f1294381870f0eee39841c74395872a130a1aec61106b91ee653282f514c51ede6428a688f470b245bb4727813e0bcc393434f8f460d3a3dac7b3117e01a447247b380ca018c4f04465875e11342ff858d062611920d4c2cd039612bc0d447af814a278a13cc12104f220123d6c16d04151e3e13c828c8e4b12442498724818719d41ed80c286e30dc42b5455d8e321e3a1d5c3ab123102ae1d580aa81430bbc05041c586de07121cfc6670ab90c16248839e83271154182416f832605ba372c6e504fd1eae202883c861b137418647a78bd239aa3d2c60318551e8e176896c86db0db415047a1817e363236dc2dd0bed07c60f886da82fb05f4283479d8c1e0a923cdc2d7028e04a409185cf03ee3482050c4e309e6028232dc2ef05e20e822fbc5f70cb51e3e6178c8e868319c46a785e9190a32841bf81291ada0d022d9c1b11acd13fe19d85b287df1c641f744cb8d0613fa0b9c4610bde04ac08c84cb02e62cac3c744cf805612ac26747958bde1e52182c12906091e6616c8d8f0396155a3caccad0f291d7e0e68cd08b1f181c0a982d71bd217bc3af812d0b1d1cb671681470c0e0b5c39682ac8f2f114c2f78e6e8f2b17bc09584cb0232369c52a837e8f17114c2f7812b0f16132a3c7ca550c411e2e08c8b448f0f17bc68b85a318491e06330862b0e751dfe1cd802a8ed30bcc3b447618b022bfa3afc1530ebd13fe30384fe8ebf181c3a5475786e21322251c4a31aa91aae355828e8a7317cc29c43b98cde1722170c3b91991028617082f1014200aa2a4c3bd00ce289a1ebc54908ba0f5a3aac6071cb91d4e2ff88d48e9f011c243452f8a5e158a3a6c1470e970b5c15482ad04f21cb60fb85ce8df7049c0ed82948dc339a401246c787861114033853705ea289c66f83388d5732f41464697815a02cc3a284088713125c11a8389070e0f7c108467f830a03e2331c6fb19b9195616b89628b33166464c463d8a6e0ce22bfc4451bbd15ce2bf85728c170c4c1d28a2c80eb049c03a45bf8baa03aa2ddc5d504e1168630782db1179166e16e859b101e00ac366459b85ba0a94071843d033d164601b81c3016d15be2ba859a8aaf16ac0158af48a8f155c219452396ea10ca27dcc710831107623e819886e311d40cc41ed895a33c4716895705b224ac35e40af875e07b2036c15306e2034403680af0e510f860ae8ac2878f118433b85eb160233bc59885bb193a16fc38243358c160aa2194c6c71b410b3e0a4817a84df170c32a41a992ae1a020c8c8011aba26d20aec263035209bc19a815d15de06445078ae7034a0b3c3928493065210bc1e0872b031620ea0d4c19104de0b3c3928329085e0cd450783c3034a0f1c3958685023a06a40518c49186506a65478ce314e606a43bd43c782ba283c1e180a5034a2bac05187350e7e170c3578c33023a325c0b9433586520644137833503220f1c33f82d10d2d0f1e324842f034a1a141518039111a222c574872d0ebd0cd65bc8af0865309bc71c819084df0f1c13781910652283c67e85a086530b3c392826f04c210bc67e819115d2276c46286bf152637f4493426f84de2c14167872503222bbc130832915b610bc0528a0f15d626c41df84630eae33dc39f814b023a1abc64b8c56865310bc0528a0f160a2bac1df8c910e7e1abc12e852284df0644446888b12362bc2077c00b01dd06460c88257017503d605280f482c731ac0b141a98eb60ca20c8c191126206442d0894f059e1c940d4815d12a2124c137826d085e24dc1e0818a83531eec3dc8493121a33f44a88663126e33e42a38c6308921ccc4a584b90b220efc4a641918b420b3c392819103520cd412b89fe866b057422585eb160209bc21786e7023a0a54136822f083909b6166865883530b3c39284931116026c1368a930ade19a40d4426d859e1c944e0809b0e7e1abc136842f0782272c1f089f083230b3c39289c10e66318c0c884fb160a0cd227dc67313821ce43ad873318c6112c2f58b0106fe15a429a85a50d56191c2c485bb09f60efc2da45a5859619620c8c755013606443a945a184ae29122b7c94f15260cb4578441d94220cb452543e180c6289a17ec49f0bd615bc58042cf84ae02ec12b8369019a291210ec2cb1cbd064616785a481fb276c3998e0b083a106c64940cd8e4a064407e82fd043a0332193c4af1c5a255c69c421d958603c416b81470c0e0ab43a78a68819b03f407885a101fa0bf40c8872515862b0453e8d2f109e21340a3848d043a2b143148ce30bfe29a43be8b8716b62a84051842f0162068c3a5832700fa0f840938121019a0432051c48d0145168607e8ac301e2395c53442fd8e4a03f456182fd095a127c31587c501e2127c2c0862b0cc218f4426859e85fb16844cb421d858a2b1207ec19101fa2de40c880fd043a098c2468669160a1d3425b84b9089218fc3b0842f07961b84443888905fa2b5a3b0c26d0135) (ReplayFast.packedGroup 6 0x2f412682a300be1a1401c811d01ce031c257848d081e04b40ae8443185a12ec07a87350e7e175462886af147e339c07b81c90de21a4417983a307961a041c2887684fb110c3f9426d85161be2022c51b03c2011450542679bc62e7a132c0c700da1a140d284610546099c132827d0ce600e45eb8e3917a20b442bb880f17ba035c14c878c84cf01b434282a300720694133826d05a215dc407878901ad09b6133806d0d0a0a8c01c81a512be1e7c06b8576825b1004300812d07ed099e71c806c84cb32d458085eb0c021bc451f41b38c0a341a0d4ca3f0a2e0c02096c4610bbe18040d940c7835201b603680c7025a0fbc497406d825a031c538826d018e04b449789c10e6601b425881bf04ce29b4497881f14de19bc1328b9f06ca04ca133c8d90ffa2c7c1b68a66818f04b416a83eb059a133c225806d025a123427f80c70cee099c66384d50b75099e33b89c10e6e31ac225848d0ab611ac40e857906ca16ec15040c7891a04b41f5844b059a01b4235818904ce123422584ff13821cdc635855b14c201e44e78629018d156e22587f3119e275a27fc8dd0fe6235a235c9f50fe6281a166c3eb099e054c16686070ce63314156815d04e2175423582a106fe1b240f1845d0429133e1f5806d025a236c1318a7714f2123422587f314be18a40c489cb018e27521f5c12d04ae245a036c3eb025a24bc03683ef94de270439a8c510c0615d42f1866104ca1e0452c80f114d2329c4e88271060a200c2ea85650f710fae096806d05ab0b5419ac6690d2501b6096826100da09b6497833514e101b6136826100da12c432a8475090619bc3c280f084db09840968a6e80db09b4130812d00da29c40968335865a2962132c11d023e1eda036c261025a29c4536826104da04b4537812d0962195424089c10e6e31ac3778733139609944e8806d14ce2c846ec872114c62a7c03483ea80db18a440f88210766163473180af14ca01b4531426d84c204b449741db98661f12096c33504da076c09683ef0bd634bc2678c85023a13fc5428ca704aa27ba27fc32d09fe09544ec44ff865a395c03c86290312031c12c88de899f270439a8c510b861ccc24684a10ab6133c1fc8657060a18a419686ed013e0bcc1b58c7314f5133e4e0873718d61cd462885c30e661c6c225855b150a047c32b83050282329c0af809f05e627bc02f8c7319021f146588aa887df04b40ed85eb066a395c136848d128a0fbc26784b308861f944a043ef8e661c6c3668d2f129104b60ed83351cae12bc0a985850c0e0ff46428ca10f320fbc096850f09fd161619a8e570bd6169c4e0873718d61bbc092826d0962272c32a8585090200ac42b87ef109e1ff45b982710fba21122d3c125066a09b425887b10b0b054c16b865506c631f22adc5a714f9076e0ed825b0669076e3238585066a09b4258885910b62a0c1968ad105ba156c56185ef04b206fc24781db1001156e54181410ab609543ea46478b0a09b425881530c0e272c16b8655055a11d40c081f70f2e181c4e0873718d61bbc2588acd10b627b456182710baa1f7455387e908ba354a2c2c26d128d133e25987da804f18ac33086470c82009c1bf43ef8bd616143038b29093a3284267879906620c0c2a083ee866b09b4078427b84f60cd23c3cc2714561e1a136c26304d91e1e1e08a268d6317546e1426d84da15b20b6c45502d91a9e2228dca8a17039c285400b886e002a001c5030005162e3398cee814313dc05040c1817e03021b1c1cb06c50bf6095879a838f19cc17e406d85ae01b2082c105038d10a63028cce80030234000442386d21eaa169c2d30f490cc6229878686430dbc19840c78796270439f86af0e6e31ac399871b0896123425080630d4a289c07c808d030a057c026842308521bb4326858b0b1a031c35886a681af038c01580d684db19cc2f58cef04da09740b2825704260c82400c12d05291ffe6f080f88b7716ec0ae47d988be1f623fdc0d70dc1109631484248feb215c42a8d38884b0f142598b870e6e17e421286ef1b051f6e4b087da8fe734fc67146e1828e257c37047978c0e2ca426787968fb724f43ed893a8fe330b406647eb888634723f4c45d184a174e16c81cb0a8a387c2e947e589720efc64347dd80d20f1429b8d628fb7028c25a88a507661fa449f47998bde114c61245d38f32177c2e9476986721da40af47d98296049c03b81788faf36d4627837e8fab27b41588a82869311141a4420384062d823b8c11f125d101e5cf840717e105b60b687708fa7128c3838cf28557181c0a582aa8fa30e5415647cb827a1d1a3e3cd3d1ad1130e5688ab3159a2b0c55d84c31339016602c8c5c8f8b2ad46718a7a8c3b31dc632861c8eff111c08f815e8c3b0edc30e46ff892a3252366cce312691a6e29b86ff015d06d60da8cbe88f311e46988a848a272b44163899c88f30b1c23c448f901e1b320bec17d1b2911e6162898286db02f41db8e3e8693123c34d432f827a112c6a1414d829a2c6a186c2ef05e21dfa043c349007a154423c80870619084e2ee836c83c7144c197400b8a22084c0f1800b008a32246ac476b8c56200a348c22d0d21015602a876a8f8723c40338aa68173180c05c84328f83051c0d043a189e60bc42ab83a08a170f24285460d947e09fa0b8c3fd0c1905ae0b8816b087d))) (q (ReplayFast.packedGroup 6 0x29c34f869d0eca0a6c175406d99fa002c13088a0803319cc008815d001600ac00c8c2d0e661cd46318c51009a0c14030806798f633e4160865905ce28c447140618ce6162c0b28b0112e21d842b8861118d2117465a404d84c222a200ccb010ad2162c29a83f9001612342508cfd0c52006413889c1065a1ccc39a870d0e361bb42e18c510cae0c14017809106d61414053869f0d3a1bcc3b282f70bae135c2fd82eb0c9e07cc160865900f10066485890f076616346698a4d0b6900060ae8001071a0114221800b185a1ccc39a873718c6170c6288c6b003226e44a9889b113a31ec09e811f060a195c6a282b7005e0134046810f018900660058c2d0e6e31ac377873307f212342508cfd0c5224444db86ed04e20d5459089a104be1f744ad400182ba110c1fc800b0032000461683a70e6618a463189b912a60aec3b340458016229c45b8903058e31ea000c15d001630b4399873518c6170c62880011372254c44d889d18f6351409e811f060a195c15b802f021e0302000cc2d0e6a31442e187330e36002c2468cfd0c5224444db87df0fc6305c13883050cae16340f483590a0a193400085fd0bf6136a00ccc2d0e66002c4d489db15c90036033863c80170114005825b01e1002e030800b001a01146978a6e801b01b40a3860308c201143a0878b001a0c8c00c811d07c22b344788443185a12ec1e587390baa1a54589875b0c4214d42db85b90aaa0c8200cc06d028e2c243a0800d0c061e2c0228da716620f4c02f807707c22b344788c2d07961cfc35780f7017a0b74394400d80da051c301878b0e822c2402284b1154a1fac006811d024e048434a885907c223c404f80a516262acc17982dd054a10241fa847518c100362468045154a01b40a386030f161fac25a873f0d5e1d0400684af1b4e017c00c85d511e22b0c33f84ba8033369c23082950c42086c069400d808a178c537806d08c238b40a382db0c0609e400687d9011500360368e2d028e2c24022860309622a9400681270e9900362d08e2d028e2c243018461095e32243ce874d07ea016c01b8b0b030a2c0a005c061008a1234005800d11b229b4538875914b1003600c806d08c201140a384af0c0e0034039811d01ba03c446c8a6d14d20f2c22184bb16261a5437385d505e6027c6398a6481bb0ff42f48ca106761882039c00d00da38b42578957008a051c62b83d300be01dc46c8a6d01460f2c39f86af01ee0b5c2e0400d80da38b425789570032011424684b1154a12e439a85c300e604740c388d901e2027c0528a6505ae0bf43468755001a1b7402386f480e712340228aa509721cdc377860700da00642308147095e32140bc87eb00be29b453182d713961d544e8819b0a6e076200cc04514dd002e036846100c201140a384af001601cc07a88bb0bd61d7c00c811d024e048406b80f101ba310c140802b08f611fc241862d0366322c51b853881bb0114036810701ba1df45ad8c2d1c1230cc06640dd83b60372083c6bf0b861c6c39a80dd08c61f12045c4af0632035c2e781a108fa022a00cc06d0bd61d7c45d8073001600642308045028e12bc6d38295052201dc70281b3020e0cfc21b812d02d60a843008c2f00460a0a083c5eb0ebe12c431086010506008c07881dd185e31a438c82230502191414f84710722041a096c61519e903d6030807300da0114258868301ea1e542468a8304fa0f82039c00b00da12bc4ab86071c5a1f643a6400b80da01140a384af091a2a9425c87330e6a1c6c2e18c51001601cc45d85eb0fd60374096811d01e20a540eb80d2825b12340c380f1013e30cc3e280cd197631ca06ec8f319c6237a069c4611b4e0a54148803b010a005c14184010c02186a039c00b008a01b4258868301ea1e540ad400b808a01b42308147095e12c44ab86071c5a01cc2f58c2505ae1d3415681270df6002c14a40738c0e051c34182d713961f4200cc06d08c201140a384af091a1d8c4af817b0072034c2f58019138a34b40968073147e07240ce819f01ae1b8442f875910ad0066230814702f61d8c01c895f02e62a943f584b50e661c6c039801900de0674671885d10be1fea00cc5eb08c2051c0bd8763007212bc0968553041628dc00c801b01ba18140cc8c7d185e06a2039c461028e05ec3b1803912be01ca105c039095e154c1fb80530839034e03681470ec604744af8173008a034c07a815b1a5a067467187770efa170c5ad819f18661fc20cfc461028e05ec3b1803912be1e4c3c887fa833b11840a3817b0ec600e44af882f10621fea0adc045091a2a943f584b50e661c6c6718a8281eb011456840d388c2051c0bd803900e712bc4ab872c80c301b40ad806080d712cc1e285371bcd0186035804500da01840e484f51c5a207c2f58a3e80c301ac036814703460114246807300c229645368a7119c617fc16286290efa2e1c5ad8a6301ea299c069819c81eb2c1c1d9835719a629947118a68818f008c1768ca1026901ce23081a302e60c9c2f587f51a72213c0398d9d1062217c422844300be0b14212406b80da011442c846114de216c035404584c60974168806d05461a1401c846104ca039c06381a5028e12bc514880f033e11d423e80bd00a634a404280f5026a011402f824d05ce185c10589d2849b028c1e58dac81eb01b40d28147033e) (q (ReplayFast.packedGroup 6 0x4e0368012803f104c009401b833a1b2a009c04d0026026c4294013816a007c009801b0046019c0418033013600ac176868f07b619ec3ae8845108e0d9c07b40b581361e4a050ce570001019e01582ed07ad01360268023013602843e7404d8066112c011809b05da1e4c42d8ca1081a213c4238061166500ce04d801f0f61008e04d801f0f62026c3c98023023a0bb408f884f05fe2082011c01b0026007c01980810136215c3f78063004500ce04d801f005612ac00983ff05de006c019805f010611742a780c507460f544298137089612d439b8c6b02be04e40a0843f0c0e20c2019c09b10ae00cc011c02310a604dc00580730f9d008e04d801f00560bb40098023025e36cc0988845169e0f241b383cf16a1007e04d885b003e1b7c1768ca1005612ac4ab885300ce1f3c418884f009a38bc0154067803e1b7c033401f803e069c0d28066803f007c04dc2570001007e00f81bc809b36f442f401f816a131400f84e30056013405a83db013613bc2c18587098a0f5400984e900360954042855119de031c05dc4611af9007e015804d016a0f541ed84610026008c00f84e9003606a40088609017603b40f2862306fe10f4145817881db004c271825506fe33040f3828b087a369a05dc0130036085c04240b5861a0924382409b80560bb417880ec809b118401584ab0026008c00f80b5016e095c026809b0306316c0de81051432353c33383e68137069c033c00b10a50136009801f016e02d412b846100563754429800b0026007c05a825708c202dc0158dd510a6019c255895709e613dc271809b01762c242ab804d02721c1405e83a3090a1f3a05dc2df0d0611e45ee409b84ae0bb41788ca10b02127c33c838108f20e8c42987cf10620be4427406780560f442ce8704804f120423a83df0705004611a80008013181c3b64001800202ec405802701e2002404d82ed0ce6290c3d3400981760004500880b004e03c404d867314862c042c585eb05c6004400482670e9e0de2008c58b0ce60bb42308067038e0caa000c0f10002114c1fe802705da15b433985e9093a004465a8b01148615843af843503be31a2008c0f10022002c05d86ea804f076c0f0809b0bd6009a0f0c63f01e1076e05d80f103c2000450080bb01e207840008a5103b600240d2896b03e6118407880bb0c0e32d452741db81e202ec0f0800114a207a439581e103b603c400080bb1016026c3398b010b1617ac6e28213080e078c51b837883d302ec4b581e903e7231450941e981e2169404d41e19942026a0edc15d01e1076619e8347087d072624e85f10b460c0c28f41b9893a35220d9c85d1092163442a41af96fa080460241a9847a08ec32d419f8a6e198c328419d98a2170c32b8df1060905ee0078023022a1ef2036c4f700d9043e08787bb11ee0eec47f41739c761b4413f416b82ca08520b1c47b08ee0a1c38c41618e3224720adc45503c2249462986fc821f14c42858add077a2b7a083c1cb0ab103de03284cc81eb111c04540f38a561ac465840dd894e36043b340d38a823862065c211070208cc39e40c585de0bb41a6406f80de0b3a060c45d0365029e302845d18d902460e787f6811b15c46178c691c51022e67181630ef101ce225813d0ca62322036c02b01aa0132022c35d1bad004600080f30c7d000613180010ada2c1400584b104ae1baa000c0450ada19cc0ae80010022162c033811d0ff2263c2e48601146e18142f5875f16022c1403683250d1633f443d406d84ba06a2022c56d0ce600442c580670b9218042f5898f00160112033c98f0bd617243008a3f0c0a32b43af82911b4e0a0c21b80230d1500462b68b050ce60004073815d001612c40dc806700da004467e835a80db002c2588907023e0042033c6730bd6162c58082cb02ca095c12e82130dca06a2022ca370ce60dfc0228a3f02ca09b41bc40618e6e31ac39a85c30e66318c08f813d1a8a39b432b404d89c60e82022c7e1005f17ac3af4019839a07243554011826606e45cf4001800219ac0088045003201840ae4011808a0064000815d005e19f42ba8ca5066a0b04008402f805e011600c8001008a019c335804c80cf19f41e385eb131e2c042e48e5707f604843008283035101361398cfd12050116000866b008a000200cc001009a09cc00c404d80020574335804d1b8a002c61687330e36019c67189b880cf002c4c6404d8016181c02283b904e622da022cdc504e60112008cc7b115624b2000c001160a15b2000c00102ba01340088061985a33f43998c6311ba33e40308a6080230134000800b115a002c4c081af0016004436b897d0c5206bc230815d0886002c24689730bfe0b140b083a30f922e1c1d9897712f201f418a80cb069d01860d7814b11d61d4408a821c809b0004017c15d001612c4099826103720114339801919fa0d6c5cf4019801622b2008c00b12fd0006000846102ba110c00580110ce6162c2e4898f02ca17e43028019005e22e447189a7115500be2f5875f0016123467e8783115e22d40e382c511660efc4614019835e0ca2008c01104c2240a008c00b19fa098445b4001800219cc008815d001600641c6802f185a1ccc39a8c6318a2013418280670fce0182017c3f9091a1284314806d04e2270439987350dda170c6288657060a00bc048836b0a0a) (ReplayFast.packedGroup 6 0xf2c005899d091a039c03b8aa7043e1124399873718c631ac11c8a830466251c09e839300c235143a382c1158602f4537811d0996183c2698b3484732b242468077154e087c3998c63001633e44ce42339592002c0de82330c1e0b640fa8461120108ce1198ac880ef2b2456683cb0016267407381bd091a08e44a3845f00ee2b443418e1701462fac54187350e7e0f340a585c30d5e2acc61980a5023a34ac07c424d8d422a0a03bcdff156608e44a38ac904de0c546ff8ab30b561f340738c33023a29bc564800b037a102c42c895f00ee197211ccac9159a0f2c005899d01ce0e4c68c82c10e66318c6a280bd188608cc3018b348467002c4ce8cfd15a1082e53383b711b101de03b80248413005c20181111a5107a6150824d0c81072e2f5806d08c233c42f3814b002609e20cec49908b2034c01185dd04ad030e61c8773079e1d7461b4001800223b424681e911e500064788791000210bc1b2819c8003020c45888f30f2219c436f80c3036e23a40e588e50d7223bc2c687530002237a0e5c0c311d2020c36f81b70ce2116445888f30f22111418981cb11be1af4678814b0baa179c29a801308d209e447340c38106030c0ce849909521e4422c86710dbe370450c81b7060e0b3459e820911be1af4678814b0bba179c14382568413020c45888c511e507ce06d8b43004907a604186891161020e04181e9034e1b7c4784075834e116c03a41e9810623c436f81bf035323643c8816111e106763c8808c818f0494063416784b601b40468a6e828b181c0b3413f828e06641228d10821708e411d820a81e30b5445f40b9801627a2020cbfd17e608245ae403388b204fc119810b162a04fc3338459017211cc23d847f0c6215d40198e31098e17bc2f681a90aae07a4122823901e201041178281028900ce30186310c6600ca0a2c2ef08fe042c09f82ff0cce180c22c839f0c4606740f985291c8d03c631984ad0aea03c40a2842882cf116431141458aea06dc2a3814502ce2c92186c4990cf1042e333845902160c34263410b8cce042c718830d88e602e209fc06d027e0c0604d885885ff199c22c82ff0b2e11cc26385c71a690bfe2de84591a690bf604d88a48003126400042e58b120b920e2c50106de0d440e242f9813629ba142c28519d5038618e80e1073501460ff805082bb0574534401b80361d9a17bc09b11b10bc6330828285df199c21942e1879e353a14ec48b1cb5072e0a1829c82f71124170415f89be057a0b1c1cb02c505e61758178804719c4011401d803a05ea006c3c900190bb61d283e2839315ec0e44019803201b201ac0350a110bae3af806c85cf0cdc3b442e389261f4a169c3af0d350a7614e84670f450a7625285ff08563112146c12b05a6125422d829d02da13b41468c891ccd014e1af849700a50b6e3da870e85ab27841de89e285a7179429042d1813636144f642cf8bd60a52043c00b14fd020e00588ec80b3143c043405380a61f1c041405380a60162166c42f11ca0bd447340cd819a2afa165c4ab072d0aee15d88ed078608d215dc3c1077e23ba15bc00b156a33f44c942a58b5e0a92156c2ad156e0edc47642ad87960ecc47442a595720ecc55541ed8cc207b2091c123004904de09b8ccc85471404187429b8306066214cc31f02e1076e0058a6a82bf13941b0815e82e3076c0b8429180162b22145c6010c0a03dc063864484b3026c053cacf014e266c67e8258814f002c12c408d8ce20232000c0a7000109361268000837306e400040cb8196000210ec21d00010a0e3b5800083cf079c0004281871200020f2c1e50001078e0f1800084ff1bec000427d8ec2000213cc803000109ce67d8000834b0694000426d98e60002063c0c7000109ae2b88000845f08bc000422d845a0002118c231000102ce0598000844f089c000422b84560002114c2290001088e11180008443088400040ad815a00020ebc1d7000109a6135800084b7096c00042658afa00020eec1dd0001098e1348000815302a400042618502000212ec5810001096604d8235159a00ac42a81618ce217ac01140a799e21af4053850d0bba0582126c62d0c72093212ac4a50bfe05046338746811b1d7424a844f190a17a465085e104aa2be415080470c5e0dec3ba808d0821095e0b0800084ab290c2f88af281bb18a406e40b181620002126c57d011908d604d8ac682ef026c4cd4075828e01d40bb806f0242035c734802482f3076c310400583de00120b1c60702f20ab2009c01302c5058600981608467004c16941078026041a046c0130119036e00980da843b004c63f40458026011210dc0130e95085600985d28427004c3f442118026123a105c0130f7d07ce009852283d3004c36d41e7802615720f2c0130ae5078e009869683c3004c2c741978026065a0efc0130b29076e0098c68838f004c31a41a9802617da0d2c01306c50676009893882df004c0b7418380261d120bcc0130e85057e0098c8a826f004c2cf412f80261cba082c0130e6103de009871881e3004c3b740ed8026176a063c013185d031600984f8804b004c01240c18646154205ac0130182176a036c09b103d019e34c8000809b09540004033802638aa015c09b14d9008e00982a103c6126422c8e4e803f096400040138136007c0098853026e217c00586890f9d)))) (q (q (ReplayFast.packedGroup 6 0xc143bf854b0d65001e04d89ed013602d445f804f02b202c43f680a113c21ecc044844d000e279418980770ce2023457e89e7023e2d5412a813304a2008203bc09b000e279402780a113c202d445f87b30fda1a3c4f1807706920d944f34007813602d405080ad009e056404488bf0f6627843f6800707b60f3c4f18417011a279a056c09b13c222fc1e480f10d1e27aa050c0a107aa353a050c09b016a1fb46a7867107be02844e8404f813602d445f80b1122a116c02789eb0d1e278c05689e113da126433a84c70ad60f6c4ac819113c902b604d804f13d61ae44f6404f81362454027809b015a026c0588649016a22fc1ea89e50176256467f81fa8177026c06489ec809f013c04d80ad9a9e27b2027c09b122a030c07b81a7098a25644e8809b016a01dc4f189e1122a116c45f80b10c921bfc4f387d705ea15fc5c98c13023a03bc2c882b5191202ec5b886e9015a35640f7804f180503de04d86df13d9030e04d80c30ce227b2061c09b01620f3c4f2858d092e19242d780b5117e15ac4ac80ad03f6181c1ca82c11a4902d604d80a7016a1a8c48a40b58136029c24c80b513d60fb46a540b5813602d44f180a709321fb42d786711a9e023472183dd13ce27842c989e4816b029c1f28d4e8163026c01989ee8143126422c8d4f0bd602840f483f0814f026c4f6409581360a42002c09b000900be08485328043026c4ec40098136002c557400580162a8a001c2f1000a000c12e8011016602c404f809b005e029c0108211052a25d45388cfd058e29ac12680088043000c017825d0042001400880b10136025433881bc815b27bc3a989d8814f073409440958ce20984316825d18fa02cc05680b1013606fc17587c103c6090440281630c1900be2f5809b04ba004405880210c6e001433885e70c26177401781db037a074a017ce3b029e041c1218e24804309741508067000a000c00880b101360da401080c3016a044407187c08043019c12e8283000a000c00880b3015a02c41b48021013602d4017811101361f04097824102c500861b4825d0006001424f864308ee11ec15080670506004405980ad0162026c347837d187230dc04a80a701fa06846c4824901ee013416d8b5516fe00845ae40fd8136060c27585630366044c07b40a7813606dc07e8bba812b026c141836904ba000c002802f093e0a842b581cb08f100be5d28bf7180e008460d400584ba026c24f802f05060a8404a80050ad6072c16f400584ba00bc14180950d1e00441508c3900060df461b809b014e02c41b4824701ee044c0908115175a07d420c816b0e922e84002820103fa3962090cbf917fe0a8c3a4809703a209145cd41158042307401a86d5012e07441228b9c822730046118021175d03de07b8c0e81fb2f845e58bed006a31c415140b5837e03f204ac04d005e09740088003012a026c03380b3015a02c41b48245048e08fc7098e11022236a40898085085a197c0df409584ba00bc150849f0c8618bc23b847b00ce000c00880b3015a02c404d8369012a096c0268245047e0fd40888113032a02d457f806c8227066435d81510306340c5e187ec822306f407ecbcb173e2eec0108bec81ef2fd45d18c09181a0704280855503e1025612e802f0506000c00880b101360da404a82ad04b6096204acc0b17f6307c0108ba8805f000c167825b04ba0044058802f04ba026c24f86710cf2096446c897514e203f4535402f813619c40ed402189f60702004c02b11b225d4533820b0f41000e12e801100060024036821d016604d42f480f704c10076222819e801317ac004800304ba0044059826118fa18b417581c7147d0026001825d002202cc058809b003a06f4010821d012a09840d6847b08ee18bc07b8009026200bc18181e7063e05c40aa8a3e801305242308c35001228fa07bc62f08ee04d429d84550392052414c80f6812b09740088003016617ac2f48134805f02cc0968130804300bc036401d8dbe007414481e4803b000c12e80110162026c0db8341140617ac147400380060b84089809b04ba0454088801101620074010809504ae06da04ac2d71a12090430382ae8043007408980210806000c254815f04ba0c3434780110162026c24f804d012a069c6a784c50d1e023413e8132812b12a408881130806005c0db809505be116c10482530b5a14bc296401d8dbe000e178802104ba0044058809b06d204840de80030c0e09bc11f801c84df181c08a81110551095e3aa823f0555000e16f8479178e2ed40018bda824305340df812103b5000e0018418829b0534122880e849b0f3c1af8b1d1baa09246f54239993e134c52a41a9813606a2119c2d70421087e1e183c1046907d65d68baf0b622eaa0f2c67104ba0a820d6c4e709c2059607b8260828b19c40a281650339053e2e8814f1c75034e06980ec82732b44164899c825f002c04382c5159504b60d6849b0bde14ea094c29300d901be055845500dd048e097856e817f002c4a140ab8252048a015c25b005501de3d788be80c32b2456683cb001626740308abb017e09340308abb159a2b24005899d07b2163456884ad0b120f2c05f80e7037a21646c7860f05b2359423d863101460cbc2428733128e04e405581f50abe11843a88d0f06ba01145598289050a240409681d903ca147a030cac9159a) (q (ReplayFast.packedGroup 6 0x1400083c9001a00040028497079e076c09880530dc5009e12d81ef003a008617c83010042009c0d982d9005e052c13d80450bda084a017c0270366008401981350262085410987990baa09c41f04027806600841808027000201840178123026100be0198095020e04d4246832f009e02f42cc8136804f00cc04a8107026a009c1598130804f00840678137006604d42468301004e318c39984b90766048c03c4027806600ba010c033012a041c09a848d000a112425b873318c6009c010830105b2077a010c005007e06cc16c8005004200fc0d9860f03de00cc09a848d089212dc39b86ef095a0184000839d026e011c700847b00b604c405780a0808f00140198061000207bc0198135091a162412f806b000d00fe0198135091a112425b873318c600be04a8cf9020d00860198135000a123422484b70e66318c04a810702660084013ccf9036500860198135000a123422484b70e6a170c01080270bde09cc08e8c330281009e0028007170207bc29b8135078a123422484b70e6e31ac377813100d2114c2f782e6804300cc09a800503de0f142468449096e1cdc377873518a20f840f28cb1060a0474098814b01e6075c00385371bca0ce200ec02705f208fc0178001036606d408383b7060218a467182c50eee1de43bd8c5118d61c4c01f8497004204640ed807507c20f7c003800503960072010c23f0b1a04c4232800508ae0f7c010829707c100fe2c681c90266346c20f838e804f00bc000803f004e0be201fc23f020e078c0fd40278602065c098815305ae08fc314802f00020edc2c682d105a6001430381e10d82086c1f082410486003c1fc8491023e2c7c684838f031e04cc023803f004d00be11f802f036206ac098817d020d00be11f85af071a01940d984d9020e00bc0be8130805f13646a68d0f005e07a2032c23f02de04c422d8cab026601940a380d102ae1d5c16083e9172a0012032ccab0266116c11f85ff020e04e472087a91b32001405e831107d201f4032810c82df08fc3148ce308ca1ddc0028cdb1ba604cc37b83e08283098c000412b803e0002093c24717b103de1ea800481bf06c4000405d863a017206cc4891a7502fe0fe81990752058a056c0bf01ed019666d85331b4900360008133000a00341f0825b03de1b1c168400d800204cc17c8005001a041c336811d186615fc36183e118d604ac3e58130801b0004002813305f202b411f806501b200340ba83e10cda047461986bf0e36338c19881b2801b019406c800103b6189422d81a7000a0be40998301023a04ac1f081e5088a04ec38e870104b607bc0b7800d000d036600080050266029425e84950982108c1f04065815a08fc314800505f204cc180800100ca12541f081e507f205d417181a706e2392422d813701be036412d812702de1fdc2a9826680cb000400282f900ca15ac0d9817506620f82032c06502860504083856b026101960028133000206342b5813102ea01941f08195023a27720cac001014a0eb42188b48831b00140998001020e0b0c67c818d0d961b3c08e8c510d5a15240038e73000a0be409981b704e60a342ea852b07c1064631382a681070c54002400183520004126819503220bf4041872303a5064617b8741049905de100819903220f2c0cf407983de096465182c104de08d412c81ef0c560b7416c817700f222ac10486610e7509be019825884ab192c3bc410382060042048c457062a391404841758266105c098412782ea37ec093802483b7069c6e8409b8136076a030c09b00c104e604d8138819b026c06640bf813602fa129c09b0e29093604d88f08107026c04141678136059a043c09b010d08fe04d8ad08423026c4c9420b81362662104c09b1581080604d82ba83fb026c15241f581360ada0f8c09b133d07be04d8acc83d3026c26141e781361dc20f2c09b097d078e04d851283a7026c45841cb81361f0a0e4c09b0a0d040604d8100838f026c69941bd813606f20e0c09b10a106ee04d81ba836f026c0db41bf81362a120d9c09b1505068604d8a64833f026c558419981362aba0cac09b11d9064604d88e68307026c533417181362af20b5c09b1329058e04d8ab682c3026c5624155813625020a8c09b14f9053e04d8abe8293026c426413781362aea09ac09b159104ce04d8ab28263026c4a3412f8136250a096c09b126904a604d89488243026c535411581362962089c09b125d044604d89828213026c4cb41078136267207ec09b12e903de04d890881e3026c53840ef81362b2a061c09b14fd000604d80008177026c0058aca81730bb419985b10c1502d61af8daf000902c624b8686815b00cc6978094814f013400340a38bd6008e17580228143098c00340058136298c04d80051086058405340058136028c5548005132233f405040a38146026c49d80051322029c050809b18f633f41608ca31551029e04d8aa68147026c4218461026e2a9a050c09b1545016e69284610296016a03bc09b037d00c629b83c91b61001e04d8077122a001c05c895913d21fb4050812313d600c43998c63014e328c16082d91a2900c604d8c2d053a028c1d889e713c622fc01889e08143026c00380b912b227a4246868913dd01de04d8007017225644f48c7b0582029c6518cfe809f04f41da8819141100860a083f9088e) (ReplayFast.packedGroup 6 0x56403b804d000e018c0018b4d023e32140a74003824200b41058159025601dc0a6804d000e12bc0e0800301ae08cc03f859b010e005405d829b011611d423e8483088217ac322805504ca0a2a001c02d041605640958077009a001c01d80370072099c0018b1f010e198464280bb01ea053a001c25b00f204ac11d80e3000601f405f80008063018c095402d84b600b4018812b00f20e8c1e4821f076e09240cc80b502c500c612d8079025601340038029005a0e8c1e483c3076e06640408162805b00b4095804d000e018c12d8079005218740b180311c5e03ba018c13d13b62cbc35486b508361ffa016c12b009a001c12d8079026a00a64e0873f0d5e12341e580630cfe01ca008c183014604da002c0f10b1a060a000cbd300021b5404b80a700a2014c5db8bc903fe2efc1218be7048207445cc400180a62edc000803517bd00060288053010600140298bb714aa2d5c014800117ca140c0ea86d5012e01445e48d2701260ae45cc824517b100060028a5516ae01440298bb7179208c45c48001173209045df808f04922f9a002c05317c601445e4825b00f2015c02c80111712145404282b917b2001429e8b57000209145cc400580a2014c0088b89176e2f8c27e802d03aa1b6401881cd044a00345f58047080a014c5db8be309fa09ac31d800517d201142ec85cb0189021602980510107000c006405984b608c45f2807917c616c45f3812700a20ae45e440578a6e029a029c05117922c5c58c822d045e2e245f28057042e00ec0298be30a22153404185af00b22f7c0e280c10a4a149c15f861900aa016c095405980b208e2041c05317c601e42e28bea80a7015c10b8007045e2f945e98207177e090c0298be680af08bc5f2822d171201445e48b5700022e645e9805717c6083c003826900f216c45f382b9024d015e10c8241177e08140034051844e08a45c48bb7005a08ec115823d046e2e645f28be7177e140c0288bd2800302f4074800080a716c4041403197920af45e7401b8b5e14dc0188057167616da002c05300360012040c35f0101013e0278ca080d312ec03485d505e609b2041c25b00f10206041839a80b7039c02d405781ce015a03fc0e7010101f607383f280f7039c0de407781ce01da000c10d000101d61f2800080e30f74000406f81520002035c1a30001010e303804280d3110c06c406589e2057a030c3650119016e191808480af0c8c1fa400586a60012029c34d0009013e17d8004809714fc00240498a8a0012023c4510009011618b80048087054c10d4041863616a201fc041035e0834101403d98de05ea017c30505e6195c006809f04d900260048210804f00141f4800080430514128806c803f021c088401d87be001200dc03d003a006c28e804904ee10e445d807f02b5006e01e801b07161464642829e8037007400d88bb0a7a007c237847b0c89007e00e801b003e05a414a401f803a00f400d88bb061201fc1a3807101fe29540ec800701fe181c69487ad0529006e00e8a55003609ac132853d08aa008200dc01d18fa00bc013803f00fa1fdc008807d00be000400d801e807f00bc013806d003a29546ab849d082a11540b684c902d202ac037825b020a015c003810f1b4500be01e83430a860c2c0dc862b02ce00ae04d812101e233f407e4027807e009c02681c2804f0cf400e800118fa017c110801101f602641cd801f8342060c1b980fd027e069c04d401d807a017c179801d004e00bc021829f0612150c28c8347003e00fc000802b022605740d0830507861c7a01fc2210205007e00f806d00021fdc008804500ee096c0bb803e808b31f424c84c9021606da021c01f009a00bc68585f5190900fe67681a0805f00bc026801f011100be00e803d005e0a7c2f9828f090e0a52017c347004e29545888c8f0c5e0082013c61f0a7a29542288265004d007652a851d009209dc228801d004f09ac010c5e902f1007613b803d0a3a10e40248a550bd21144322862f02f1006e11d823d068900360068021047e04d404a8cfd020d0036010825b03de007400d81330392003412d81ef004208fc1ea80270b12092461e8355090200fc000802f0786092c02181e3058a34240d940438c5212941748b390e1500fe006801b004e092461e847106aa0724010823f18be3364083813103c62cbc21080dc805f003412d801b07aa009c12481cf026607bc00080a5078600bc0488043016d00be5c6824705722e42013c00d07aa006c099825b03de008461f8c41020e02f406a8001014a0f0c0f18d8c8037003400d81071022096c0f780210039006e010825b03de006c00ec01d026d006e0c4800d07be0084058801b036e08fc4b285890ea6093c0d9401b801a009c6418136801b009c09b800d0096041c1ee800504b607bc010823f058e00bc099801b026216cc0d883e11ba211c406a8d470736162421d831105d201ec3bc80070dde14dc353401b82660b1c31484a5003623141f082f903661254198402f804e04dc006804b020e008411f82c70c520f741af8cab0262365436982e51a8d0036013813708b2008411f802f020e276c46286bf03660034303849706be1c441e78dd5036e052c01f80450dfe0be2022c30107c21cf4248809f030e087406582f9023a1e3a01fc19301660e0c70e84d0805f009c09b825b03de))) (q (ReplayFast.packedGroup 5 0x56030800c802700cc000400b86ae128c0c8837680131b1c00340038002125c1c08727070d0006006800300020482001c0031ca60024616873318c6002c00080fd19f20452000c0030e820002001c009003630b439a8c51088600ac07f80010922118412d85eb00f2006400981f504c211ec3178003023a0a540ee816502f2012c14383c50029004e000801b04b601e41df8013002b052c00f401384b601e400d83bf0012110c616873518a212440158001003217ac2308733001612841fc801f024a309429a80130d1218a41c7816b0dda0d5400a80c7034a012c2948525008209d40808398802b00ac2f5800108c2309413f80090036110c616873518a2124400c85c3001631f408d8014802700ac2f5800108c2006c12d8079077e007c6128607024a002c13f8009088630b439a8c510922006439b86ef0b861ccc38680ff03e2009463e811b002a05c400980e50091004e01480130c8a11bc0f5843f018a0c441118d930acd009629a8125018e069402582c10079007e0048c2d0e66318c005801f03e233e40df401f80121244344818b003d006e0158001001212441fc81c101de1294230825b0bd601e413f801b0186231410581470c52338c3bb877b0b861c0c3568355006206641c7802d02c611d423e818102fe31f401281f304ca038414582ca806317ac0d68261147e18bc0ee801302f100b6000814700f2002424883f9071e058c07186bb00d6087c61980a5023a325c6d3401b805600042f5827f04b601e423080ef038200240a58043184a082c0e389db0e0e1c5c00d84dd009607ac00982610c8a06642b4813b030a0dd200dc0010bd609fc0e080430416276c35f8461184a096c03c80c718fa046c00a816303f604aa00ac02918fa181c000814b08c2036c00d801504c2009418e8426805311c46cd401b81b600040a58015004a07dc070834b00b9005600080090922088404e809f00de061c03d846c800300242488001025e02b400a86890251005600a8001015a00240978c2d0e66318c67c8e530259005600081308013000400481310012000409780ad02aa33f43c08128801300240a78121117604d2004c00b00120334084814919fa05840918079053a1ccc6318cf902a207b40064009801a1e0445d848d001603c434480fc800730b439a85c3091a061c04f806880030564001800b03760134003825b00f2270439c875b0e7e1abc39b86ef089600c409587870d4a0f2c05e800101f2027c01481850012006c0068069009e0332001c135005a082c0ac812b009a01dc003806300062d6400a811d0cc202ec01a80c305ae054c33240358562095467140158256) (q (ReplayFast.packedGroup 4 0x1b400484970026000c17c819b04ba006403a801d08b219c40338173054201940108c7501da001c00b800f022e07e4143805b18a600fa001c00b000200243478079003e0be407884a50c5205741fc8491001a079c08980110d6e1ddc00a87170dda0d540018075003a0f3c3a380051b71000e00f800b02ba044c22381e7001209740014015803e002c000800902ba0be412e80eb0baa19c41504011803e002c004815d0b86314400d400d803e000400480f105f2125c12b811519c61df42e68cbf004603f2005c00d0002007c03680608013007c0368001002a003412d80790e4a007c000815d034200441e1800903ce044c2bf8447001600ac0c1400b814a0fe40008499189a30cc2ea86bf0d8a1c240054009801a004400f81a1000212640128183004e03f40ed800901ed009e12d8079001a007c0d08011004a060c717800102ba009c01480070d8e00ae07b8d4e8053007c08a80210001009e00f88c501e10096000845b003e009407e83ab06e632bc08e805f0286322408a402581920002011c6710ad50026008801f0342057412d80790012007c000845b00da19c40ce802309be034a008c01f0342057412d80790002126400f86711a9e0094013807104a602e4008402581be330a00fc0010146003200dc5bf005d00660008d4f0019) (ReplayFast.packedGroup 0 0x84a9003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23301 : (runProg 6 (evenMask 217) (s23301,get4 s23301 0) p23301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h29 h30 h64 h78 h87 h88 h92 h93 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4332 u22 22) u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R (R Z5438 u22 22) u26 26),Z992,Z992⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7487 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z188,(R Z4668 u62 62),Z188,Z188⟩,⟨(R Z1305 u93 93),(R Z5668 u32 32),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u109 Z2326 109),Z3310⟩,⟨⟨Z388,Z4897,Z388,Z388⟩,⟨Z1772,(R Z6040 u16 16),Z1772,Z1772⟩,(R u49 Z2528 49),Z3656⟩,⟨⟨(R u109 Z659 109),(R Z5246 u26 26),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1990,(R Z6900 u64 64),Z1990,Z1990⟩,Z2780,Z3976⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4432 u26 26) u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1071 87),(R (R Z5468 u22 22) u32 32),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z2217 43),(R Z7841 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u14 Z249 14),Z4734,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1369,(R Z5755 u32 32),Z1369,Z1369⟩,(R u45 (R u43 Z2383 43) 45),Z3378⟩,⟨⟨Z488,(R Z4959 u22 22),Z488,Z488⟩,⟨Z1833,Z6340,Z1833,Z1833⟩,(R u49 Z2579 49),Z3716⟩,⟨⟨Z776,(R Z5283 u62 62),Z776,Z776⟩,⟨Z2048,(R Z7214 u64 64),Z2048,Z2048⟩,(R u87 Z2828 87),(R Z4044 u62 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4512,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5492 u22 22) u62 62),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,Z2242,(R Z3207 u94 94)⟩,⟨⟨Z318,(R (R Z4800 u22 22) u26 26),Z318,Z318⟩,⟨Z1572,(R Z5775 u32 32),Z1572,Z1572⟩,Z2477,Z3452⟩,⟨⟨(R u43 Z522 43),(R Z5015 u32 32),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1875,Z6680,Z1875,Z1875⟩,(R u124 Z2663 124),Z3765⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5318 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2064,(R Z7315 u16 16),Z2064,Z2064⟩,(R u88 Z2879 88),(R Z4116 u62 62)⟩⟩,⟨⟨⟨Z146,Z4592,Z146,Z146⟩,⟨(R u88 (R u87 Z1235 87) 88),(R Z5597 u26 26),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,(R u124 (R u107 Z2278 107) 124),(R u124 Z3291 124)⟩,⟨⟨(R u87 Z345 87),Z4845,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u88 Z1659 88),Z5839,(R u88 Z1659 88),(R u88 Z1659 88)⟩,(R u113 Z2508 113),Z3517⟩,⟨⟨(R Z588 u16 16),(R (R Z5212 u22 22) u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u109 Z1924 109),(R Z6805 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113),Z3842⟩,⟨⟨Z931,(R Z5373 u32 32),Z931,Z931⟩,⟨Z2088,(R (R Z7382 u16 16) u64 64),Z2088,Z2088⟩,Z2978,(R Z4246 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4348 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z5444 u22 22) u32 32),Z999,Z999⟩,⟨Z2176,(R Z7617 u64 64),Z2176,Z2176⟩,(R u107 Z3037 107)⟩,⟨⟨Z192,Z4680,Z192,Z192⟩,⟨Z1343,Z5683,Z1343,Z1343⟩,(R u45 Z2330 45),Z3320⟩,⟨⟨(R u88 Z398 88),(R Z4927 u32 32),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1779,(R Z6168 u64 64),Z1779,Z1779⟩,(R u49 Z2532 49),Z3672⟩,⟨⟨Z724,Z5253,Z724,Z724⟩,⟨Z1994,(R Z6926 u16 16),Z1994,Z1994⟩,Z2787,(R Z3998 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4452 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1124 88),(R Z5473 u22 22),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u43 Z2224 43),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z276,Z4750,Z276,Z276⟩,⟨(R Z1409 u92 92),(R Z5760 u32 32),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3392⟩,⟨⟨Z500,(R (R Z4964 u22 22) u62 62),Z500,Z500⟩,⟨Z1841,(R Z6400 u64 64),Z1841,Z1841⟩,(R u113 Z2604 113),Z3735⟩,⟨⟨Z811,(R Z5296 u62 62),Z811,Z811⟩,⟨Z2052,(R Z7282 u64 64),Z2052,Z2052⟩,(R u87 Z2832 87),(R Z4062 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4562 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5497 u22 22) u62 62),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u43 Z2247 43),Z3211⟩,⟨⟨Z328,(R Z4805 u22 22),Z328,Z328⟩,⟨Z1591,(R (R Z5781 u32 32) u62 62),Z1591,Z1591⟩,Z2483,Z3460⟩,⟨⟨(R u107 Z547 107),(R Z5020 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1879,(R Z6730 u64 64),Z1879,Z1879⟩,(R u124 Z2671 124),Z3810⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5323 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2068,(R Z7326 u16 16),Z2068,Z2068⟩,Z2887,(R Z4202 u26 26)⟩⟩,⟨⟨⟨Z161,Z4608,Z161,Z161⟩,⟨(R u88 Z1239 88),(R (R Z5611 u26 26) u32 32),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u45 Z2309 45),(R u124 Z3297 124)⟩,⟨⟨Z354,(R Z4861 u32 32),Z354,Z354⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5855 u62 62),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2513 113),Z3581⟩,⟨⟨Z593,(R Z5216 u22 22),Z593,Z593⟩,⟨Z1943,(R Z6842 u92 92),Z1943,Z1943⟩,Z2734,Z3854⟩,⟨⟨(R Z957 u23 23),(R Z5377 u32 32),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2093,(R Z7386 u16 16),Z2093,Z2093⟩,(R u124 Z2984 124),(R Z4254 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4356 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1016 88),(R Z5448 u22 22),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2202,(R Z7722 u64 64),Z2202,Z2202⟩,(R u107 Z3045 107)⟩,⟨⟨(R u1 Z201 1),Z4696,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5694,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u45 (R u14 Z2336 14) 45),Z3325⟩,⟨⟨(R u65 Z434 65),(R Z4935 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1784,(R Z6244 u16 16),Z1784,Z1784⟩,(R u113 Z2552 113),Z3683⟩,⟨⟨(R Z749 u16 16),(R Z5268 u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2018,Z7010,Z2018,Z2018⟩,Z2815,(R Z4010 u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4476 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1137 88),(R Z5480 u22 22),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u107 Z2230 107),(R u109 Z3143 109)⟩,⟨⟨Z289,(R Z4774 u32 32),Z289,Z289⟩,⟨Z1421,(R Z5764 u32 32),Z1421,Z1421⟩,Z2435,Z3401⟩,⟨⟨(R Z507 u78 78),(R Z4985 u26 26),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1858,Z6440,Z1858,Z1858⟩,(R u113 Z2616 113),Z3756⟩,⟨⟨Z821,Z5302,Z821,Z821⟩,⟨Z2056,(R Z7293 u16 16),Z2056,Z2056⟩,Z2841,(R Z4084 u32 32)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4570 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1194 87),(R Z5502 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2270 107),(R Z3235 u64 64)⟩,⟨⟨(R u87 Z334 87),(R Z4809 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1606 87),(R (R Z5788 u32 32) u62 62),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2490 49),Z3465⟩,⟨⟨(R u107 Z556 107),Z5046,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1887,Z6758,Z1887,Z1887⟩,Z2677,Z3817⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5342 u26 26) u32 32),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z2078,(R (R Z7352 u16 16) u64 64),Z2078,Z2078⟩,(R u113 Z2928 113),Z4220⟩⟩,⟨⟨⟨Z176,Z4626,Z176,Z176⟩,⟨(R u88 Z1245 88),(R (R Z5616 u26 26) u32 32),(R u88 Z1245 88),(R u88 Z1245 88)⟩,(R u109 Z2315 109),(R u124 Z3302 124)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4866 u32 32) u62 62),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5862 u62 62),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2517 113),Z3632⟩,⟨⟨Z609,(R Z5221 u22 22),Z609,Z609⟩,⟨Z1964,(R Z6868 u64 64),Z1964,Z1964⟩,Z2769,Z3875⟩,⟨⟨(R Z962 u23 23),(R Z5406 u62 62),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2098,(R (R Z7397 u16 16) u64 64),Z2098,Z2098⟩,Z2989,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4366 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1028 88),(R (R Z5464 u22 22) u32 32),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u43 Z2212 43),(R Z7807 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z227 65),Z4720,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1361,Z5701,Z1361,Z1361⟩,(R u109 Z2358 109),Z3339⟩,⟨⟨(R u65 Z449 65),(R Z4954 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1819 107),(R Z6272 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2556 113),Z3708⟩,⟨⟨Z772,(R Z5272 u32 32),Z772,Z772⟩,⟨Z2043,(R Z7062 u16 16),Z2043,Z2043⟩,Z2821,Z4024⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5484 u22 22),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R u107 Z2238 107),Z3189⟩,⟨⟨(R Z297 u78 78),Z4783,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 (R u29 Z1468 29) 30),(R Z5770 u32 32),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,(R (R Z2459 u16 16) u64 64),Z3434⟩,⟨⟨Z512,Z4998,Z512,Z512⟩,⟨Z1863,Z6605,Z1863,Z1863⟩,(R Z2650 u60 60),Z3761⟩,⟨⟨(R Z825 u78 78),(R Z5312 u62 62),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z2060,(R Z7302 u16 16),Z2060,Z2060⟩,(R (R Z2866 u24 24) u64 64),Z4098⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4582 u32 32) u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5588 u26 26) u32 32),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,(R u124 (R u107 Z2274 107) 124),Z3260⟩,⟨⟨Z341,(R (R Z4828 u26 26) u32 32),Z341,Z341⟩,⟨(R u87 Z1616 87),(R Z5805 u62 62),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2503 49),Z3493⟩,⟨⟨Z565,(R Z5198 u32 32),Z565,Z565⟩,⟨(R u45 Z1904 45),(R (R Z6778 u16 16) u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u49 Z2694 49),Z3828⟩,⟨⟨Z924,(R Z5353 u32 32),Z924,Z924⟩,⟨Z2082,(R Z7371 u16 16),Z2082,Z2082⟩,(R (R Z2971 u26 26) u62 62),Z4232⟩⟩,⟨⟨⟨Z183,(R Z4644 u62 62),Z183,Z183⟩,⟨Z1283,(R (R Z5652 u26 26) u62 62),Z1283,Z1283⟩,(R u109 Z2322 109),Z3306⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4872,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1756,Z6007,Z1756,Z1756⟩,(R u113 Z2521 113),Z3641⟩,⟨⟨(R Z615 u92 92),(R Z5240 u26 26),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1969,Z6872,Z1969,Z1969⟩,Z2775,Z3883⟩,⟨⟨(R u87 Z980 87),(R (R Z5434 u22 22) u26 26),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7473 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2999,(R Z4324 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4334 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,(R (R Z5439 u22 22) u26 26),Z993,Z993⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7551 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z189,Z4672,Z189,Z189⟩,⟨(R Z1306 u93 93),(R (R Z5670 u32 32) u62 62),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u109 Z2327 109),Z3314⟩,⟨⟨(R u88 Z391 88),(R Z4903 u62 62),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1774,Z6078,Z1774,Z1774⟩,(R u49 Z2529 49),Z3661⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5248 u32 32),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1991,Z6906,Z1991,Z1991⟩,Z2781,Z3984⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4440 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1072 87),(R (R Z5469 u22 22) u32 32),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u43 Z2218 43),(R Z7850 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨(R u14 Z258 14),(R Z4736 u22 22),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1371,(R Z5756 u32 32),Z1371,Z1371⟩,(R u45 (R u43 Z2393 43) 45),Z3385⟩,⟨⟨Z489,(R Z4960 u22 22),Z489,Z489⟩,⟨Z1837,(R Z6348 u64 64),Z1837,Z1837⟩,(R u49 Z2588 49),Z3719⟩,⟨⟨Z808,Z5284,Z808,Z808⟩,⟨Z2049,(R Z7226 u64 64),Z2049,Z2049⟩,(R u87 Z2829 87),Z4048⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4554 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z5493 u22 22),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u43 Z2243 43),(R Z3208 u94 94)⟩,⟨⟨(R Z321 u23 23),(R Z4801 u22 22),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u29 Z1584 29),(R (R Z5777 u32 32) u62 62),(R u29 Z1584 29),(R u29 Z1584 29)⟩,Z2479,Z3454⟩,⟨⟨(R u43 Z531 43),(R Z5016 u32 32),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1876,(R Z6688 u64 64),Z1876,Z1876⟩,(R u124 Z2665 124),Z3773⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5319 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2065,(R (R Z7319 u16 16) u64 64),Z2065,Z2065⟩,(R u88 Z2881 88),Z4120⟩⟩,⟨⟨⟨Z158,Z4596,Z158,Z158⟩,⟨(R u88 (R u87 Z1236 87) 88),(R (R Z5608 u26 26) u32 32),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,(R u45 Z2299 45),Z3294⟩,⟨⟨(R u87 Z346 87),Z4848,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u88 Z1660 88),Z5846,(R u88 Z1660 88),(R u88 Z1660 88)⟩,(R u113 Z2509 113),Z3519⟩,⟨⟨(R Z590 u16 16),(R Z5213 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u109 Z1925 109),Z6812,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2718 113),Z3843⟩,⟨⟨Z932,(R Z5374 u32 32),Z932,Z932⟩,⟨Z2089,(R Z7383 u16 16),Z2089,Z2089⟩,Z2979,(R Z4247 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4350 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R Z5445 u22 22),Z1004,Z1004⟩,⟨Z2177,(R Z7622 u64 64),Z2177,Z2177⟩,(R u107 Z3041 107)⟩,⟨⟨Z193,(R Z4686 u62 62),Z193,Z193⟩,⟨Z1353,Z5689,Z1353,Z1353⟩,(R u45 Z2331 45),Z3321⟩,⟨⟨(R u88 Z399 88),Z4930,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1780,Z6210,Z1780,Z1780⟩,(R u113 Z2549 113),Z3675⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5254,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1995,(R (R Z6931 u16 16) u64 64),Z1995,Z1995⟩,Z2789,(R Z4000 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4464 u26 26) u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1125 88),(R Z5476 u22 22),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u43 Z2225 43),(R u109 Z3134 109)⟩,⟨⟨Z277,(R Z4769 u22 22),Z277,Z277⟩,⟨(R Z1410 u92 92),(R Z5761 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3394⟩,⟨⟨Z501,(R Z4965 u22 22),Z501,Z501⟩,⟨Z1850,(R Z6412 u92 92),Z1850,Z1850⟩,(R u113 Z2605 113),Z3737⟩,⟨⟨Z812,Z5297,Z812,Z812⟩,⟨Z2053,(R Z7286 u64 64),Z2053,Z2053⟩,(R u87 Z2833 87),(R Z4064 u22 22)⟩⟩,⟨⟨⟨Z87,(R Z4564 u32 32),Z87,Z87⟩,⟨(R u87 Z1189 87),(R Z5498 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u43 Z2249 43),Z3229⟩,⟨⟨Z330,(R Z4806 u22 22),Z330,Z330⟩,⟨(R u87 Z1603 87),(R Z5782 u32 32),(R u87 Z1603 87),(R u87 Z1603 87)⟩,Z2484,Z3462⟩,⟨⟨(R u107 Z548 107),Z5023,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1882,Z6742,Z1882,Z1882⟩,(R u124 Z2672 124),Z3811⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5325 u22 22) u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2069,(R (R Z7331 u16 16) u64 64),Z2069,Z2069⟩,Z2893,Z4206⟩⟩,⟨⟨⟨Z172,(R Z4616 u62 62),Z172,Z172⟩,⟨(R u88 Z1240 88),(R (R Z5612 u26 26) u32 32),(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u45 (R Z2312 u13 13) 45),Z3299⟩,⟨⟨Z357,(R Z4862 u32 32),Z357,Z357⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5856,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2514 113),Z3586⟩,⟨⟨Z596,(R Z5217 u22 22),Z596,Z596⟩,⟨Z1950,Z6857,Z1950,Z1950⟩,(R (R Z2759 u22 22) u62 62),Z3861⟩,⟨⟨(R Z958 u23 23),(R Z5378 u32 32),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2094,(R (R Z7387 u16 16) u64 64),Z2094,Z2094⟩,(R u124 Z2985 124),(R Z4256 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4361 u22 22) u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,(R Z5449 u22 22),Z1019,Z1019⟩,⟨Z2203,(R (R Z7753 u64 64) u92 92),Z2203,Z2203⟩,(R u124 Z3079 124)⟩,⟨⟨(R u1 Z206 1),(R Z4704 u62 62),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1358 u94 94),(R Z5696 u62 62),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 (R u14 Z2338 14) 45),Z3327⟩,⟨⟨(R u65 Z437 65),(R Z4937 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u43 Z1789 43),(R (R Z6256 u16 16) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2553 113),Z3684⟩,⟨⟨Z753,(R Z5269 u32 32),Z753,Z753⟩,⟨Z2020,(R Z7021 u64 64),Z2020,Z2020⟩,(R u87 Z2817 87),(R Z4012 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4480,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R Z5481 u22 22),Z1140,Z1140⟩,(R u107 Z2234 107),(R u109 Z3145 109)⟩,⟨⟨Z292,Z4776,Z292,Z292⟩,⟨(R (R (R Z1435 u26 26) u32 32) u60 60),(R (R Z5766 u32 32) u62 62),(R (R (R Z1435 u26 26) u32 32) u60 60),(R (R (R Z1435 u26 26) u32 32) u60 60)⟩,(R Z2456 u64 64),Z3403⟩,⟨⟨(R Z508 u78 78),(R Z4990 u26 26),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1859,(R Z6448 u64 64),Z1859,Z1859⟩,(R u113 Z2617 113),Z3758⟩,⟨⟨Z822,Z5303,Z822,Z822⟩,⟨Z2057,(R (R Z7297 u16 16) u92 92),Z2057,Z2057⟩,Z2843,Z4088⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4572 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1200 87),(R (R Z5504 u22 22) u62 62),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u124 (R u107 Z2271 107) 124),(R Z3236 u64 64)⟩,⟨⟨Z335,(R (R Z4811 u22 22) u62 62),Z335,Z335⟩,⟨(R u87 Z1607 87),Z5791,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u49 Z2491 49),Z3467⟩,⟨⟨(R u107 Z557 107),(R Z5056 u62 62),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1888,Z6761,Z1888,Z1888⟩,Z2681,Z3818⟩,⟨⟨(R Z906 u22 22),(R Z5348 u26 26),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2079,(R (R Z7356 u16 16) u92 92),Z2079,Z2079⟩,Z2942,Z4224⟩⟩,⟨⟨⟨Z178,Z4628,Z178,Z178⟩,⟨(R u88 Z1247 88),(R Z5638 u26 26),(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u109 Z2316 109),(R u124 Z3303 124)⟩,⟨⟨(R Z375 u16 16),(R Z4867 u32 32),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1731,Z5980,Z1731,Z1731⟩,(R u113 Z2518 113),Z3635⟩,⟨⟨(R Z612 u92 92),(R Z5235 u26 26),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1965,Z6869,Z1965,Z1965⟩,Z2770,Z3880⟩,⟨⟨(R u87 Z967 87),Z5407,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2099,(R Z7410 u64 64),Z2099,Z2099⟩,Z2990,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4368 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,(R (R Z5465 u22 22) u32 32),Z1031,Z1031⟩,⟨(R u43 Z2213 43),(R Z7814 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u65 Z231 65),(R Z4729 u62 62),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1362,(R Z5703 u62 62),Z1362,Z1362⟩,(R u109 Z2360 109),Z3341⟩,⟨⟨Z455,(R (R Z4956 u22 22) u32 32),Z455,Z455⟩,⟨(R u107 Z1827 107),(R Z6284 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2557 113),Z3710⟩,⟨⟨Z773,(R Z5273 u32 32),Z773,Z773⟩,⟨Z2044,(R Z7081 u64 64),Z2044,Z2044⟩,(R u87 Z2822 87),Z4032⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5486 u22 22) u62 62),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R u107 Z2239 107),Z3195⟩,⟨⟨(R Z299 u78 78),(R Z4784 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 (R u29 Z1470 29) 30),(R (R Z5772 u32 32) u62 62),(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,(R (R Z2460 u16 16) u64 64),Z3436⟩,⟨⟨(R u43 Z516 43),(R Z5012 u32 32),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1866,(R Z6628 u64 64),Z1866,Z1866⟩,(R Z2652 u60 60),Z3762⟩,⟨⟨(R Z826 u78 78),(R (R Z5314 u22 22) u26 26),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z2061,(R (R Z7306 u16 16) u64 64),Z2061,Z2061⟩,Z2867,Z4100⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4584 u32 32) u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z5592 u26 26),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,(R u107 Z2275 107),Z3261⟩,⟨⟨(R u87 Z342 87),(R (R Z4836 u26 26) u62 62),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1617,Z5806,Z1617,Z1617⟩,(R u49 Z2505 49),Z3496⟩,⟨⟨Z579,(R Z5206 u62 62),Z579,Z579⟩,⟨(R u45 Z1905 45),Z6787,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2708 113),Z3829⟩,⟨⟨Z926,Z5356,Z926,Z926⟩,⟨Z2083,(R Z7373 u16 16),Z2083,Z2083⟩,(R (R (R Z2972 u26 26) u60 60) u62 62),Z4236⟩⟩,⟨⟨⟨Z184,Z4648,Z184,Z184⟩,⟨Z1284,(R Z5664 u32 32),Z1284,Z1284⟩,(R u109 Z2323 109),(R u124 Z3307 124)⟩,⟨⟨Z380,Z4878,Z380,Z380⟩,⟨Z1768,Z6020,Z1768,Z1768⟩,(R u49 Z2524 49),Z3652⟩,⟨⟨(R Z616 u92 92),(R Z5241 u26 26),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1981,(R Z6873 u64 64),Z1981,Z1981⟩,Z2777,Z3884⟩,⟨⟨Z986,(R (R Z5435 u22 22) u26 26),Z986,Z986⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7478 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u43 Z3011 43),(R (R Z4329 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4336 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z997,(R (R (R Z5441 u22 22) u26 26) u62 62),Z997,Z997⟩,⟨Z2155,(R Z7560 u64 64),Z2155,Z2155⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z190,Z4676,Z190,Z190⟩,⟨Z1341,(R Z5671 u32 32),Z1341,Z1341⟩,(R u109 Z2328 109),Z3317⟩,⟨⟨Z394,(R Z4922 u22 22),Z394,Z394⟩,⟨Z1775,(R Z6108 u16 16),Z1775,Z1775⟩,(R u49 Z2530 49),Z3670⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z5251,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1992,Z6911,Z1992,Z1992⟩,Z2782,(R Z3990 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4444 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1093 u93 93),(R (R (R Z5471 u22 22) u32 32) u62 62),(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u43 Z2222 43),(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨(R u14 Z262 14),(R Z4741 u32 32),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1407 u92 92),(R Z5757 u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3388⟩,⟨⟨Z495,(R Z4961 u22 22),Z495,Z495⟩,⟨Z1838,Z6352,Z1838,Z1838⟩,(R u113 Z2602 113),Z3722⟩,⟨⟨Z809,Z5291,Z809,Z809⟩,⟨Z2050,(R Z7271 u64 64),Z2050,Z2050⟩,Z2830,Z4056⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4556 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5494 u22 22),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u43 Z2244 43),(R Z3209 u94 94)⟩,⟨⟨(R Z323 u23 23),(R (R Z4803 u22 22) u32 32),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u29 Z1585 29),(R Z5778 u32 32),(R u29 Z1585 29),(R u29 Z1585 29)⟩,Z2481,Z3455⟩,⟨⟨(R u107 Z542 107),(R Z5017 u32 32),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1877,(R Z6721 u92 92),Z1877,Z1877⟩,(R u124 Z2668 124),Z3793⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5321 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2066,(R Z7321 u16 16),Z2066,Z2066⟩,(R u88 Z2884 88),(R Z4194 u22 22)⟩⟩,⟨⟨⟨Z159,Z4600,Z159,Z159⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z5609 u26 26) u32 32),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,(R u45 Z2306 45),(R u124 Z3295 124)⟩,⟨⟨Z348,(R Z4859 u32 32),Z348,Z348⟩,⟨(R u88 Z1671 88),(R Z5852 u62 62),(R u88 Z1671 88),(R u88 Z1671 88)⟩,(R u113 Z2511 113),Z3521⟩,⟨⟨(R Z591 u16 16),(R Z5214 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u109 Z1930 109),Z6833,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113),Z3845⟩,⟨⟨Z933,(R Z5375 u32 32),Z933,Z933⟩,⟨Z2090,(R Z7384 u16 16),Z2090,Z2090⟩,Z2982,(R Z4248 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4352 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z5446 u22 22),Z1005,Z1005⟩,⟨Z2178,(R Z7629 u64 64),Z2178,Z2178⟩,(R u107 Z3042 107)⟩,⟨⟨(R u1 Z195 1),(R Z4688 u62 62),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5692,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u45 (R u14 Z2333 14) 45),Z3322⟩,⟨⟨Z401,Z4931,Z401,Z401⟩,⟨Z1781,(R Z6236 u16 16),Z1781,Z1781⟩,(R u113 Z2550 113),Z3680⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5256 u62 62),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1996,Z6965,Z1996,Z1996⟩,Z2795,Z4002⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4468 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1133 88),(R Z5477 u22 22),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u107 Z2228 107),(R u109 Z3137 109)⟩,⟨⟨Z283,(R Z4771 u26 26),Z283,Z283⟩,⟨(R Z1411 u92 92),(R Z5762 u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 (R u107 Z2420 107) 109),Z3395⟩,⟨⟨Z505,(R Z4979 u26 26),Z505,Z505⟩,⟨Z1851,Z6428,Z1851,Z1851⟩,(R u113 Z2612 113),Z3739⟩,⟨⟨Z813,Z5299,Z813,Z813⟩,⟨Z2054,(R Z7289 u64 64),Z2054,Z2054⟩,Z2834,(R Z4072 u26 26)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4566 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1190 87),(R Z5499 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2251 43),(R Z3232 u64 64)⟩,⟨⟨Z331,(R Z4807 u22 22),Z331,Z331⟩,⟨Z1604,(R (R Z5784 u32 32) u62 62),Z1604,Z1604⟩,Z2485,Z3463⟩,⟨⟨(R u107 Z551 107),Z5043,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1884,(R Z6748 u16 16),Z1884,Z1884⟩,Z2673,Z3813⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5326 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2076,(R Z7345 u16 16),Z2076,Z2076⟩,(R u49 Z2898 49),Z4208⟩⟩,⟨⟨⟨Z174,Z4620,Z174,Z174⟩,⟨(R u88 Z1241 88),(R (R Z5613 u26 26) u32 32),(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u109 Z2313 109),Z3300⟩,⟨⟨Z360,(R Z4863 u32 32),Z360,Z360⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5858 u62 62),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2515 113),Z3613⟩,⟨⟨Z602,(R Z5218 u22 22),Z602,Z602⟩,⟨Z1960,(R Z6862 u64 64),Z1960,Z1960⟩,Z2762,Z3866⟩,⟨⟨(R Z959 u23 23),(R (R Z5380 u32 32) u62 62),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2095,(R (R Z7394 u16 16) u64 64),Z2095,Z2095⟩,(R u124 Z2987 124),(R Z4274 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4362 u22 22) u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1022 88),(R Z5450 u22 22),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2204,(R (R Z7758 u64 64) u92 92),Z2204,Z2204⟩,(R u124 Z3083 124)⟩,⟨⟨(R u65 Z221 65),Z4708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5697,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u109 Z2356 109),Z3328⟩,⟨⟨(R u65 Z440 65),(R Z4942 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u107 Z1815 107),(R Z6264 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2554 113),Z3688⟩,⟨⟨Z756,(R Z5270 u32 32),Z756,Z756⟩,⟨Z2021,Z7025,Z2021,Z2021⟩,Z2818,Z4016⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4484,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1146 u94 94),(R Z5482 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u107 Z2236 107),(R Z3153 u93 93)⟩,⟨⟨(R Z294 u78 78),Z4780,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1439 u26 26) u32 32) u60 60),(R Z5767 u32 32),(R (R (R Z1439 u26 26) u32 32) u60 60),(R (R (R Z1439 u26 26) u32 32) u60 60)⟩,(R Z2457 u16 16),Z3432⟩,⟨⟨(R Z510 u78 78),(R Z4992 u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1861,(R Z6560 u92 92),Z1861,Z1861⟩,Z2628,Z3759⟩,⟨⟨Z823,Z5306,Z823,Z823⟩,⟨Z2058,(R Z7299 u16 16),Z2058,Z2058⟩,(R Z2861 u64 64),Z4092⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4574 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z5505 u22 22),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,(R u107 Z2272 107),Z3237⟩,⟨⟨(R u87 Z336 87),(R Z4812 u22 22),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1608,Z5792,Z1608,Z1608⟩,(R u49 Z2495 49),Z3488⟩,⟨⟨(R u107 Z558 107),(R Z5193 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1890,(R Z6763 u64 64),Z1890,Z1890⟩,(R u49 Z2682 49),Z3823⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5350 u26 26) u62 62),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2080,(R (R Z7357 u16 16) u92 92),Z2080,Z2080⟩,Z2946,Z4228⟩⟩,⟨⟨⟨Z181,Z4632,Z181,Z181⟩,⟨(R u88 Z1253 88),(R Z5642 u26 26),(R u88 Z1253 88),(R u88 Z1253 88)⟩,(R u109 Z2317 109),Z3304⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4868,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1742,Z6005,Z1742,Z1742⟩,(R u113 Z2519 113),Z3637⟩,⟨⟨Z613,(R (R Z5237 u26 26) u32 32),Z613,Z613⟩,⟨Z1966,Z6870,Z1966,Z1966⟩,Z2771,Z3881⟩,⟨⟨Z970,(R (R Z5431 u22 22) u26 26),Z970,Z970⟩,⟨Z2100,(R Z7422 u64 64),Z2100,Z2100⟩,Z2991,(R (R Z4320 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4422 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1034 88),(R (R Z5466 u22 22) u32 32),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u43 Z2214 43),(R Z7829 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z244,(R Z4731 u62 62),Z244,Z244⟩,⟨Z1365,Z5704,Z1365,Z1365⟩,(R u109 Z2361 109),Z3372⟩,⟨⟨Z459,(R Z4957 u22 22),Z459,Z459⟩,⟨(R u107 Z1828 107),(R Z6288 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2558 113),Z3712⟩,⟨⟨Z774,(R (R Z5275 u32 32) u62 62),Z774,Z774⟩,⟨Z2046,(R Z7169 u64 64),Z2046,Z2046⟩,(R u87 Z2823 87),Z4036⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5487 u22 22),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u107 Z2240 107),Z3205⟩,⟨⟨Z300,Z4787,Z300,Z300⟩,⟨(R u30 (R u29 Z1471 29) 30),(R Z5773 u32 32),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,Z2475,Z3439⟩,⟨⟨(R u43 Z519 43),(R Z5013 u32 32),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1867,(R Z6650 u64 64),Z1867,Z1867⟩,(R u124 Z2659 124),Z3763⟩,⟨⟨(R Z827 u78 78),(R Z5315 u22 22),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z2062,(R (R Z7310 u16 16) u92 92),Z2062,Z2062⟩,(R u88 Z2873 88),Z4104⟩⟩,⟨⟨⟨Z139,(R Z4586 u32 32),Z139,Z139⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z5594 u26 26),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,(R u124 (R u107 Z2276 107) 124),Z3262⟩,⟨⟨(R u87 Z343 87),(R Z4837 u26 26),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1618 87),Z5807,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2506 113),Z3498⟩,⟨⟨(R Z586 u16 16),(R (R Z5209 u22 22) u26 26),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1913,(R Z6792 u64 64),Z1913,Z1913⟩,(R u113 Z2712 113),Z3830⟩,⟨⟨Z927,Z5359,Z927,Z927⟩,⟨Z2084,(R (R Z7376 u16 16) u64 64),Z2084,Z2084⟩,(R u124 Z2973 124),Z4240⟩⟩,⟨⟨⟨Z185,Z4652,Z185,Z185⟩,⟨(R Z1301 u93 93),(R Z5666 u32 32),(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u109 Z2324 109),(R u124 Z3308 124)⟩,⟨⟨(R u88 Z385 88),Z4879,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1770,(R Z6025 u64 64),Z1770,Z1770⟩,(R u49 Z2526 49),Z3653⟩,⟨⟨(R Z617 u92 92),(R Z5243 u26 26),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1982,(R Z6877 u64 64),Z1982,Z1982⟩,Z2778,Z3885⟩,⟨⟨Z989,(R (R Z5436 u22 22) u26 26),Z989,Z989⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7482 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3016 43),(R (R Z4330 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4346 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,(R (R Z5442 u22 22) u26 26),Z998,Z998⟩,⟨Z2175,(R Z7611 u64 64),Z2175,Z2175⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z191,Z4678,Z191,Z191⟩,⟨Z1342,Z5676,Z1342,Z1342⟩,Z2329,Z3318⟩,⟨⟨Z397,(R Z4924 u26 26),Z397,Z397⟩,⟨Z1778,Z6120,Z1778,Z1778⟩,(R u49 Z2531 49),Z3671⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5252,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1993,(R Z6916 u64 64),Z1993,Z1993⟩,Z2783,(R Z3992 u22 22)⟩⟩,⟨⟨⟨Z35,(R Z4448 u26 26),Z35,Z35⟩,⟨(R u88 Z1122 88),(R (R Z5472 u22 22) u32 32),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u43 Z2223 43),Z3105⟩,⟨⟨(R Z270 u22 22),(R Z4749 u62 62),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1408 u92 92),(R (R Z5759 u32 32) u62 62),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3390⟩,⟨⟨Z499,(R Z4962 u22 22),Z499,Z499⟩,⟨Z1840,Z6392,Z1840,Z1840⟩,(R u113 Z2603 113),Z3733⟩,⟨⟨Z810,Z5293,Z810,Z810⟩,⟨Z2051,Z7280,Z2051,Z2051⟩,(R u87 Z2831 87),Z4060⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4560 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5495 u22 22),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u43 Z2246 43),(R Z3210 u94 94)⟩,⟨⟨(R Z326 u23 23),(R Z4804 u22 22),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u29 Z1588 29),(R Z5779 u32 32),(R u29 Z1588 29),(R u29 Z1588 29)⟩,Z2482,Z3458⟩,⟨⟨(R u107 Z545 107),(R (R Z5019 u32 32) u62 62),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1878,Z6725,Z1878,Z1878⟩,(R u124 Z2669 124),Z3794⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5322 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2067,(R Z7324 u16 16),Z2067,Z2067⟩,(R u88 Z2885 88),(R Z4196 u22 22)⟩⟩,⟨⟨⟨Z160,Z4604,Z160,Z160⟩,⟨(R u88 Z1238 88),(R (R Z5610 u26 26) u32 32),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u45 Z2307 45),(R u124 Z3296 124)⟩,⟨⟨Z353,(R Z4860 u32 32),Z353,Z353⟩,⟨(R (R Z1674 u92 92) u94 94),Z5853,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,(R u113 Z2512 113),Z3553⟩,⟨⟨Z592,(R Z5215 u22 22),Z592,Z592⟩,⟨(R u109 Z1931 109),(R Z6838 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2731,Z3847⟩,⟨⟨Z934,(R Z5376 u32 32),Z934,Z934⟩,⟨Z2092,(R Z7385 u16 16),Z2092,Z2092⟩,(R u124 Z2983 124),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4354 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R Z5447 u22 22),Z1009,Z1009⟩,⟨Z2201,(R Z7631 u64 64),Z2201,Z2201⟩,(R u107 Z3044 107)⟩,⟨⟨(R u1 Z200 1),Z4692,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5693,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u45 Z2334 45),Z3324⟩,⟨⟨(R Z429 u13 13),Z4933,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1782,(R Z6240 u16 16),Z1782,Z1782⟩,(R u113 Z2551 113),Z3682⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5257,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z2017,(R Z6995 u92 92),Z2017,Z2017⟩,(R Z2813 u23 23),Z4004⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4474 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1134 88),(R (R Z5479 u22 22) u62 62),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u107 Z2229 107),(R u109 Z3139 109)⟩,⟨⟨Z286,Z4772,Z286,Z286⟩,⟨Z1412,(R Z5763 u32 32),Z1412,Z1412⟩,(R u109 (R u107 Z2421 107) 109),Z3399⟩,⟨⟨(R Z506 u78 78),(R (R Z4981 u26 26) u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1853,Z6432,Z1853,Z1853⟩,(R u113 Z2613 113),Z3741⟩,⟨⟨Z820,(R Z5301 u62 62),Z820,Z820⟩,⟨Z2055,(R Z7291 u64 64),Z2055,Z2055⟩,Z2840,Z4076⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4568 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1193 87),(R (R Z5501 u22 22) u62 62),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2269 107),(R Z3234 u64 64)⟩,⟨⟨(R u87 Z332 87),(R Z4808 u22 22),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1605,(R Z5785 u32 32),Z1605,Z1605⟩,Z2486,Z3464⟩,⟨⟨(R u107 Z554 107),(R Z5045 u62 62),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1885,Z6757,Z1885,Z1885⟩,(R u124 Z2674 124),Z3816⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5340 u26 26),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z2077,(R Z7347 u16 16),Z2077,Z2077⟩,(R u49 Z2902 49),(R Z4216 u32 32)⟩⟩,⟨⟨⟨Z175,Z4624,Z175,Z175⟩,⟨(R u88 Z1244 88),(R (R (R Z5615 u26 26) u32 32) u62 62),(R u88 Z1244 88),(R u88 Z1244 88)⟩,(R u109 Z2314 109),(R u124 Z3301 124)⟩,⟨⟨Z366,(R Z4864 u32 32),Z366,Z366⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5859,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2516 113),Z3620⟩,⟨⟨Z604,(R (R Z5220 u22 22) u62 62),Z604,Z604⟩,⟨Z1962,Z6863,Z1962,Z1962⟩,Z2768,Z3868⟩,⟨⟨Z960,(R Z5381 u32 32),Z960,Z960⟩,⟨Z2097,(R (R Z7396 u16 16) u64 64),Z2097,Z2097⟩,(R u124 Z2988 124),(R Z4276 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4364 u22 22) u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1027 88),(R (R Z5452 u22 22) u62 62),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2205,(R Z7802 u64 64),Z2205,Z2205⟩,(R u124 Z3089 124)⟩,⟨⟨(R u65 Z226 65),(R Z4716 u62 62),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,Z5698,Z1360,Z1360⟩,(R u109 Z2357 109),Z3333⟩,⟨⟨(R u65 Z446 65),(R (R Z4953 u22 22) u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u107 Z1818 107),(R Z6270 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2555 113),Z3707⟩,⟨⟨Z758,(R Z5271 u32 32),Z758,Z758⟩,⟨Z2028,(R Z7036 u64 64),Z2028,Z2028⟩,(R u87 Z2820 87),Z4020⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4492,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5483 u22 22),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u107 Z2237 107),Z3185⟩,⟨⟨(R Z295 u78 78),(R Z4782 u62 62),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 (R u29 Z1467 29) 30),(R Z5769 u32 32),(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,(R (R Z2458 u16 16) u64 64),Z3433⟩,⟨⟨(R Z511 u78 78),Z4996,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1862,(R (R Z6568 u64 64) u92 92),Z1862,Z1862⟩,Z2647,Z3760⟩,⟨⟨(R Z824 u78 78),(R Z5308 u62 62),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z2059,(R Z7301 u16 16),Z2059,Z2059⟩,(R (R Z2865 u24 24) u64 64),Z4096⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4576 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z5508 u22 22) u62 62),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,(R u107 Z2273 107),Z3258⟩,⟨⟨(R u87 Z340 87),(R Z4826 u26 26),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1615 87),Z5803,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2499 49),Z3491⟩,⟨⟨Z559,Z5196,Z559,Z559⟩,⟨(R u45 Z1892 45),(R Z6773 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2688 49),Z3826⟩,⟨⟨Z920,(R Z5351 u26 26),Z920,Z920⟩,⟨Z2081,(R (R (R Z7361 u16 16) u64 64) u92 92),Z2081,Z2081⟩,(R (R (R Z2968 u26 26) u60 60) u62 62),Z4230⟩⟩,⟨⟨⟨Z182,Z4636,Z182,Z182⟩,⟨(R Z1278 u26 26),(R (R Z5648 u26 26) u62 62),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u109 Z2320 109),Z3305⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4871,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1754,Z6006,Z1754,Z1754⟩,(R u113 Z2520 113),Z3639⟩,⟨⟨(R Z614 u92 92),(R Z5238 u26 26),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1967,Z6871,Z1967,Z1967⟩,Z2774,Z3882⟩,⟨⟨(R u87 Z979 87),(R (R (R Z5433 u22 22) u26 26) u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2101,(R Z7467 u64 64),Z2101,Z2101⟩,Z2997,(R Z4322 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4430 u26 26) u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5467 u22 22) u32 32),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u43 Z2216 43),(R Z7839 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨Z247,(R Z4732 u62 62),Z247,Z247⟩,⟨Z1368,(R Z5753 u32 32),Z1368,Z1368⟩,(R u109 Z2363 109),Z3375⟩,⟨⟨(R u14 Z472 14),(R Z4958 u22 22),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u107 Z1830 107),(R (R Z6292 u16 16) u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2574,Z3715⟩,⟨⟨Z775,(R Z5276 u32 32),Z775,Z775⟩,⟨Z2047,(R (R Z7187 u16 16) u64 64),Z2047,Z2047⟩,Z2827,(R Z4042 u62 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4508 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z5490 u22 22),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u107 Z2241 107),(R Z3206 u94 94)⟩,⟨⟨Z309,(R Z4789 u32 32),Z309,Z309⟩,⟨(R u30 (R u29 Z1473 29) 30),(R Z5774 u32 32),(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,Z2476,Z3451⟩,⟨⟨(R u43 Z521 43),(R Z5014 u32 32),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1873,(R Z6669 u64 64),Z1873,Z1873⟩,(R u124 Z2662 124),Z3764⟩,⟨⟨(R Z829 u78 78),(R (R Z5317 u22 22) u32 32),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z2063,(R Z7314 u16 16),Z2063,Z2063⟩,Z2878,Z4108⟩⟩,⟨⟨⟨Z141,(R Z4588 u32 32),Z141,Z141⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5596 u26 26) u62 62),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,(R u107 Z2277 107),Z3263⟩,⟨⟨Z344,(R Z4839 u32 32),Z344,Z344⟩,⟨(R Z1621 u93 93),Z5828,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2507 113),Z3500⟩,⟨⟨(R Z587 u16 16),(R Z5210 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u109 Z1918 109),Z6800,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113),Z3831⟩,⟨⟨Z930,Z5362,Z930,Z930⟩,⟨Z2086,(R Z7377 u16 16),Z2086,Z2086⟩,(R u124 Z2976 124),(R Z4245 u62 62)⟩⟩,⟨⟨⟨Z187,Z4656,Z187,Z187⟩,⟨(R Z1302 u93 93),(R Z5667 u32 32),(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u109 Z2325 109),(R u124 Z3309 124)⟩,⟨⟨Z386,Z4894,Z386,Z386⟩,⟨Z1771,(R Z6028 u64 64),Z1771,Z1771⟩,(R u49 Z2527 49),Z3654⟩,⟨⟨(R u109 Z657 109),(R (R Z5245 u26 26) u62 62),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1988,(R Z6880 u64 64),Z1988,Z1988⟩,Z2779,Z3886⟩,⟨⟨Z991,(R (R Z5437 u22 22) u26 26),Z991,Z991⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7485 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3018 43),(R (R Z4331 u22 22) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23301 ok23301)
