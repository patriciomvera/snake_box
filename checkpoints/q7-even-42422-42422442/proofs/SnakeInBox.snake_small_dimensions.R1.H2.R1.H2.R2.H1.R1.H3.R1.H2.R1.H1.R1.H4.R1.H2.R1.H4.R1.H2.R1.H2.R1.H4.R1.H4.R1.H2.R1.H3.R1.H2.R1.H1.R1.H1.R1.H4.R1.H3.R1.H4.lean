import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s22294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 711652306021744664) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 1008908582655574060) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 122607358115888) (lf 114912724033677) (lf 114912724033677)) (lf 3227907)) (node (node (lf 92919001325701) (lf 1144030863785885720) (lf 92919001325701) (lf 92919001325701)) (node (lf 1053936882281627786) (lf 139650863104052) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 974937) (lf 1098992667415150600) (lf 974937) (lf 974937)) (lf 3408201)) (node (node (lf 26939175854089) (lf 139650190983196) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213615283) (lf 1004379691844468744) (lf 133603213615283) (lf 133603213615283)) (node (lf 1013431976714698912) (lf 6567833605142233874452) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 105564660326444)) (node (node (lf 12282159251) (lf 123158188507166) (lf 12282159251) (lf 12282159251)) (node (lf 12550856863) (lf 1071972719723921428) (lf 12550856863) (lf 12550856863)) (node (lf 16846250155) (lf 1071986465498316848) (lf 16846250155) (lf 16846250155)) (lf 123154966216720))) (node (node (node (lf 1335443) (lf 864778000074522648) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 139653010522156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131405666967751) (lf 130856044576824) (lf 131405666967751) (lf 131405666967751)) (lf 3522833)) (node (node (lf 11476770955) (lf 92362064068636) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 918839889582719034) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023623) (lf 738667308461096972) (lf 2023623) (lf 2023623)) (lf 3539285)) (node (node (lf 114908697059465) (lf 136352864206876) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 129757338468360) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990891) (lf 801737501433020464) (lf 1990891) (lf 1990891)) (lf 136351522775092)) (node (node (lf 972865490711134356) (lf 105564390932520) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 46734412161093) (lf 15839002719) (lf 46734412161093) (lf 46734412161093)) (lf 139654017663206) (lf 1008898685171728400))) (node (node (node (lf 11074117765) (lf 1144008873553002520) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 113262583201838) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388905489) (lf 6493884492663606050824) (lf 44535388905489) (lf 44535388905489)) (lf 3522847)) (node (node (lf 112711552835723) (lf 900814488306286620) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060967) (lf 136352865189960) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564270233) (lf 8781316789903305113614) (lf 14564270233) (lf 14564270233)) (lf 810737552788455440)) (node (node (lf 7674638256168252833928) (lf 756691601904173086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339772813353) (lf 122604942196748) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443547813) (lf 1062946280088928292) (lf 16443547813) (lf 16443547813)) (lf 116561320345684)) (node (node (lf 1302559) (lf 864793394311282728) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 1071972720797663268) (lf 44535120437257) (lf 44535120437257)) (lf 136905641205973) (lf 139647640780816))) (node (node (node (lf 11208417415) (lf 864793393237540888) (lf 11208417415) (lf 11208417415)) (node (lf 97318121808009) (lf 139652204494894) (lf 97318121808009) (lf 97318121808009)) (node (lf 1008921229322158224) (lf 1062939681140015112) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211569)) (node (node (lf 81605370723237347941498886) (lf 17046028316) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 106114751766697) (lf 7600977402648716738632) (lf 106114751766697) (lf 106114751766697)) (node (lf 1663131) (lf 1062946278612533262) (lf 1663131) (lf 1663131)) (lf 12886237212)) (node (node (lf 99516071190661) (lf 6862999530218191224862) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857181) (lf 122605076414478) (lf 3959857181) (lf 3959857181)) (node (lf 16711983273) (lf 936839987327336486) (lf 16711983273) (lf 16711983273)) (lf 684626311284719632)) (node (node (lf 123708011454623) (lf 810742494416715820) (lf 123708011454623) (lf 123708011454623)) (node (lf 15772262603) (lf 134155385225254) (lf 15772262603) (lf 15772262603)) (lf 17114783927) (lf 1144016569597640720)))) (node (node (node (node (lf 1106053) (lf 810731499300290584) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 927847087897952300) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8707854109071898132676) (lf 129757338796080) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3211529)) (node (node (lf 6198790635083801870468) (lf 774706000279355420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703019) (lf 864793395250806838) (lf 3288703019) (lf 3288703019)) (node (lf 103367511432038938879508502) (lf 6272532573176966791180) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3375437)) (node (node (lf 44531361882121) (lf 123157785034780) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 122606285029384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 876647) (lf 1098976175545794580) (lf 876647) (lf 876647)) (lf 12886237230)) (node (node (lf 1253401) (lf 1144027565653606430) (lf 1253401) (lf 1253401)) (node (lf 105565600006302) (lf 116009618112550) (lf 105565600006302) (lf 105565600006302)) (node (lf 130307497500845) (lf 1071986466840494148) (lf 130307497500845) (lf 130307497500845)) (lf 6346391609265000529936))) (node (node (node (lf 872488965) (lf 756688303369289752) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 105565196288046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8191291231262545068174) (lf 129756533653572) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3408153)) (node (node (lf 13624270987) (lf 105564390883356) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 136352328269882) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 765688906225369100) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 88520417976457) (lf 136353132675100) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152566751380) (lf 950340894631034892) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990819) (lf 15839002680) (lf 1990819) (lf 1990819)) (lf 927848738104918074)) (node (node (lf 1269787) (lf 139649251393576) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 16376291488) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1144045712696983758) (lf 6641602564839673528336))) (node (node (node (lf 13221798021) (lf 900803493190025240) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 17047224366) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085573325) (lf 6493893499862860808200) (lf 123709085573325) (lf 123709085573325)) (lf 3309861)) (node (node (lf 112711552835717) (lf 123156845395996) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810447) (lf 136353133625420) (lf 61026049810447) (lf 61026049810447)) (node (lf 1558297153620230170) (lf 87970460139534) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 139651064135696)) (node (node (lf 12013707411) (lf 1116985077168144414) (lf 12013707411) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 1071979316256817164) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1958119) (lf 936838887815708708) (lf 1958119) (lf 1958119)) (lf 17047224483)) (node (node (lf 1288081172555022350) (lf 1144016571208253480) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12101460473106039078920) (lf 950356289538883622) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1117027414004498644) (lf 1116991673298485264))) (node (node (node (lf 22541666230281) (lf 1144016570134511640) (lf 22541666230281) (lf 22541666230281)) (node (lf 792726454291169416) (lf 864793395116589108) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1728707) (lf 1062940780651659272) (lf 1728707) (lf 1728707)) (lf 3227955)) (node (node (lf 113810124972175) (lf 900818886352863260) (lf 113810124972175) (lf 113810124972175)) (node (lf 105564995944616) (lf 1144030867007111240) (lf 105564995944616) (lf 105564995944616)) (node (lf 14832804045) (lf 1062963870798839822) (lf 14832804045) (lf 14832804045)) (lf 116559171977244)) (node (node (lf 954846693886673028) (lf 6863008537417445982238) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 483357) (lf 1071979316391034894) (lf 483357) (lf 483357)) (node (lf 136354878750888) (lf 8781587019075087368230) (lf 136354878750888) (lf 136354878750888)) (lf 1143997877899690000)) (node (node (lf 123708011454609) (lf 139649519829036) (lf 123708011454609) (lf 123708011454609)) (node (lf 1679437) (lf 116009885696042) (lf 1679437) (lf 1679437)) (lf 17114816755) (lf 954868683783176208)))) (node (node (node (node (lf 1597573) (lf 954846689523630104) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 139650863038508) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707854107422429315212) (lf 134155385307184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195149)) (node (node (lf 7379454317793767399558) (lf 837756396002066460) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3020251149) (lf 1144016572147777590) (lf 3020251149) (lf 3020251149)) (node (lf 2023641) (lf 8781289767206029213708) (lf 2023641) (lf 2023641)) (lf 3408207)) (node (node (lf 10035389090457605750792) (lf 112163071557660) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3557187621) (lf 950356287525617672) (lf 3557187621) (lf 3557187621)) (node (lf 1925349) (lf 801730904363253796) (lf 1925349) (lf 1925349)) (lf 15033983022)) (node (node (lf 10330573028832560988180) (lf 139653010407454) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139650460467358) (lf 116010289201200) (lf 139650460467358) (lf 139650460467358)) (lf 130307833036972) (lf 7600770206279531741200))) (node (node (node (lf 2483134469) (lf 7379454317788934766616) (lf 2483134469) (lf 2483134469)) (node (lf 100616656707719) (lf 837769590141796398) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712209) (lf 130857723125870) (lf 1712209) (lf 1712209)) (lf 3375389)) (node (node (lf 1155085) (lf 954855485616750620) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 1117004870256787514) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101272277) (lf 1062946278478315532) (lf 15101272277) (lf 15101272277)) (lf 3482023)) (node (node (lf 114909770817677) (lf 136353266909212) (lf 114909770817677) (lf 114909770817677)) (node (lf 11437512781245968597014) (lf 1004392886252634124) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1941733) (lf 6272640672762163413028) (lf 1941733) (lf 1941733)) (lf 139651064479802)) (node (node (lf 10671579283) (lf 7379508369780556333096) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 1004396186398179364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 202317522141232) (lf 1116987275251908624))) (node (node (node (lf 2617368583) (lf 6862999526919656341528) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 139651399090222) (lf 31339370061833) (lf 31339370061833)) (node (lf 123709085573265) (lf 1062930885046861832) (lf 123709085573265) (lf 123709085573265)) (lf 3424553)) (node (node (lf 918828891648401546) (lf 100059182383132) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450033) (lf 136353267843150) (lf 1450033) (lf 1450033)) (node (lf 1810587) (lf 6567779558648170446862) (lf 1810587) (lf 1810587)) (lf 139651064201240)) (node (node (lf 1220629) (lf 864785697058684958) (lf 1220629) (lf 1220629)) (node (lf 1405154423310975000) (lf 1004392886386851854) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16040911047) (lf 134156257624100) (lf 16040911047) (lf 16040911047)) (lf 139651668533324)) (node (node (lf 10805829775) (lf 139650863005736) (lf 10805829775) (lf 10805829775)) (node (lf 114912455598217) (lf 122606687027238) (lf 114912455598217) (lf 114912455598217)) (lf 2023543) (lf 7527091316375616405520))) (node (node (node (lf 79790579942186610048679940) (lf 954868684320047128) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 1008908583192444980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531272257522516036) (lf 7674638242969750470664) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211577)) (node (node (lf 927820697673220230) (lf 837769590141796380) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 864788446778294416) (lf 139653010784332) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1827023) (lf 801728704534691860) (lf 1827023) (lf 1827023)) (lf 16644595740)) (node (node (lf 1237015) (lf 7822257243650597011486) (lf 1237015) (lf 1237015)) (node (lf 368669) (lf 950356288330924052) (lf 368669) (lf 368669)) (node (lf 7449960491) (lf 1098975077510545450) (lf 7449960491) (lf 7449960491)) (lf 79167924437008)) (node (node (lf 1008911880453079184) (lf 1144013272941756460) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1495239061920104460) (lf 129756533440554) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16846250171) (lf 7600959357463881646096)))) (node (node (node (node (lf 1597575) (lf 6198817661073102192664) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 1144026467081486380) (lf 99517413499013) (lf 99517413499013)) (node (lf 100949364644900102929465358) (lf 1071972721737187378) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3375377)) (node (node (lf 2885787659) (lf 123155905757212) (lf 2885787659) (lf 2885787659)) (node (lf 3020201997) (lf 1117004869988352054) (lf 3020201997) (lf 3020201997)) (node (lf 1728663) (lf 6125057699778824273932) (lf 1728663) (lf 1728663)) (lf 3375445)) (node (node (lf 97316511015053) (lf 16644571164) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638464533) (lf 122604673761288) (lf 31339638464533) (lf 31339638464533)) (node (lf 1925351) (lf 91270202982438) (lf 1925351) (lf 1925351)) (lf 837768497676632116)) (node (node (lf 84122774184073) (lf 1144008874626744360) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 116011631378500) (lf 1614019) (lf 1614019)) (lf 7449731119) (lf 6641584550441164013584))) (node (node (node (lf 10000343173) (lf 1144006674529714200) (lf 10000343173) (lf 10000343173)) (node (lf 1035920284480454790) (lf 954865381221548078) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436465225) (lf 5239505895649074839560) (lf 5436465225) (lf 5436465225)) (lf 3359007)) (node (node (lf 80999653353768227677749252) (lf 94561087356956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 136354475753530) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101272265) (lf 1062963870664622092) (lf 15101272265) (lf 15101272265)) (lf 3219847)) (node (node (lf 114910844559497) (lf 139652204494876) (lf 114910844559497) (lf 114910844559497)) (node (lf 16577388723) (lf 950356287794053132) (lf 16577388723) (lf 16577388723)) (node (lf 16443613413) (lf 6494019616045590200356) (lf 16443613413) (lf 16443613413)) (lf 112163273834572)) (node (node (lf 12550627467) (lf 6863008542915004121128) (lf 12550627467) (lf 12550627467)) (node (lf 15503843527) (lf 122606552809508) (lf 15503843527) (lf 15503843527)) (lf 16577880243) (lf 918813493921431568))) (node (node (node (lf 13355786375) (lf 6863008534118911098904) (lf 13355786375) (lf 13355786375)) (node (lf 11342766245) (lf 136353266909230) (lf 11342766245) (lf 11342766245)) (node (lf 123709085524113) (lf 936836692550746120) (lf 123709085524113) (lf 123709085524113)) (lf 3309867)) (node (node (lf 25840603766799) (lf 113254932529180) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 139652205379668) (lf 3288719377) (lf 3288719377)) (node (lf 1728715) (lf 8781397854696597929998) (lf 1728715) (lf 1728715)) (lf 98966985670684)) (node (node (lf 46732801187861) (lf 918821190502826014) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824091) (lf 950356287928270862) (lf 12550824091) (lf 12550824091)) (node (lf 16711999689) (lf 7674638259462424887334) (lf 16711999689) (lf 16711999689)) (lf 17047683267)) (node (node (lf 106113677910169) (lf 1144026466813050920) (lf 106113677910169) (lf 106113677910169)) (node (lf 7969930299079227113608) (lf 129757338714150) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16712130743) (lf 864793392700669968))) (node (node (node (lf 110510650499207) (lf 7527172385566955733016) (lf 110510650499207) (lf 110510650499207)) (node (lf 129204227498123) (lf 918839889180065844) (lf 129204227498123) (lf 129204227498123)) (node (lf 9003002018649834406084) (lf 129751499341832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277117)) (node (node (lf 1187857) (lf 927841584031383580) (lf 1187857) (lf 1187857)) (node (lf 92487031319406406334308386) (lf 139653010849876) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709622460577) (lf 738671706507608084) (lf 123709622460577) (lf 123709622460577)) (lf 105564056305694)) (node (node (lf 10268893331) (lf 900825489194156062) (lf 10268893331) (lf 10268893331)) (node (lf 17114341563) (lf 122605479067668) (lf 17114341563) (lf 17114341563)) (node (lf 15906726059) (lf 7674647272159237783600) (lf 15906726059) (lf 15906726059)) (lf 105562780172304)) (node (node (lf 352291) (lf 864793394579718188) (lf 352291) (lf 352291)) (node (lf 114912724082829) (lf 134154579951658) (lf 114912724082829) (lf 114912724082829)) (lf 17114783983) (lf 1117005966949859344))))) (node (node (node (node (node (lf 90119) (lf 756688302966538264) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 1116994973712465964) (lf 1466531) (lf 1466531)) (node (lf 130306155323533) (lf 950367285326413872) (lf 130306155323533) (lf 130306155323533)) (lf 3252619)) (node (node (lf 92919001391241) (lf 139653010358296) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913990596238000266) (lf 1117004869854134324) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 729111) (lf 134156257394696) (lf 729111) (lf 729111)) (lf 3424585)) (node (node (lf 44531361898505) (lf 105565598990364) (lf 44531361898505) (lf 44531361898505)) (node (lf 6863008549520194945170) (lf 1004380791356112904) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1013431976446263456) (lf 792714902036152340) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 107215270019116)) (node (node (lf 12282224791) (lf 136352328040478) (lf 12282224791) (lf 12282224791)) (node (lf 17114292407) (lf 134154579771412) (lf 17114292407) (lf 17114292407)) (node (lf 15772246187) (lf 134156257722416) (lf 15772246187) (lf 15772246187)) (lf 136349105750032))) (node (node (node (lf 1597587) (lf 7379409281792660979736) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 139654621134892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 131405666967695) (lf 130856849883192) (lf 131405666967695) (lf 131405666967695)) (lf 3195157)) (node (node (lf 13624254603) (lf 810740295393411100) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 927847088837476410) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630359) (lf 1062939681408450572) (lf 1630359) (lf 1630359)) (lf 3424599)) (node (node (lf 97317584773263) (lf 139651399090204) (lf 97317584773263) (lf 97317584773263)) (node (lf 134702322458773) (lf 1071972718918615048) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925315) (lf 129754184548400) (lf 1925315) (lf 1925315)) (lf 107215270101046)) (node (node (lf 972861642219094152) (lf 900812289283047464) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747322053) (lf 15839518880) (lf 117111747322053) (lf 117111747322053)) (lf 131407344877774) (lf 1116985076228620304))) (node (node (node (lf 13221601413) (lf 819738698689396760) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 116561118134318) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448785) (lf 7674476113383164837896) (lf 5436448785) (lf 5436448785)) (lf 3178789)) (node (node (lf 95117487743109) (lf 918828887084204060) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060943) (lf 139651400073288) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711884953) (lf 747685508603494414) (lf 16711884953) (lf 16711884953)) (lf 878301992559493136)) (node (node (lf 3422724115) (lf 6641584558137745408030) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 1004410478438940684) (lf 31339772813337) (lf 31339772813337)) (node (lf 15369543845) (lf 801730897383931940) (lf 15369543845) (lf 15369543845)) (lf 15033958563)) (node (node (lf 10551960965571011592206) (lf 7527109343968265453608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12101460473106039095364) (lf 1071979317867429924) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 136905641205941) (lf 6862999522521609830416))) (node (node (node (lf 13356032135) (lf 7822257240352062128152) (lf 13356032135) (lf 13356032135)) (node (lf 11879653541) (lf 17047486510) (lf 11879653541) (lf 11879653541)) (node (lf 1008921229187940496) (lf 6494001586253917896712) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244337)) (node (node (lf 87420906365067) (lf 819754091852234780) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390276241) (lf 1008918480139419720) (lf 97318390276241) (lf 97318390276241)) (node (lf 9224371956932425629850) (lf 8781451897892126474254) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13087801372)) (node (node (lf 117110136316053) (lf 864790095105261598) (lf 117110136316053) (lf 117110136316053)) (node (lf 483381) (lf 129756533211150) (lf 483381) (lf 483381)) (node (lf 15369576617) (lf 129753512607782) (lf 15369576617) (lf 15369576617)) (lf 6715299469142098378768)) (node (node (lf 106113677861009) (lf 819749693805674540) (lf 106113677861009) (lf 106113677861009)) (node (lf 15772278987) (lf 950356289807319082) (lf 15772278987) (lf 15772278987)) (lf 9372063017957968363702) (lf 900825488254631952)))) (node (node (node (node (lf 1138821) (lf 819738698689249304) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 954868685662224428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8117504253868195217548) (lf 1071972721602969648) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227913)) (node (node (lf 7379382255801213173892) (lf 86864505847836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 7527109351664846848054) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777875) (lf 6493893502061884063756) (lf 1777875) (lf 1777875)) (lf 3391821)) (node (node (lf 44533509398541) (lf 136351924568092) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 1004392885984198664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942183) (lf 7674728321559367811092) (lf 942183) (lf 942183)) (lf 116559171977262)) (node (node (lf 31337759285257) (lf 1117009266424315934) (lf 31337759285257) (lf 31337759285257)) (node (lf 139650863153334) (lf 122606687879206) (lf 139650863153334) (lf 139650863153334)) (node (lf 130307833233612) (lf 1071986467645800528) (lf 130307833233612) (lf 130307833233612)) (lf 6862900443329807499280))) (node (node (node (lf 1409359877) (lf 6641584554839210524696) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 918833285130780718) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092566125297806) (lf 129757338959940) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3424537)) (node (node (lf 11476885643) (lf 900812289282998300) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 7822320309438543102010) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973385289) (lf 1062942979943383052) (lf 5973385289) (lf 5973385289)) (lf 3285391)) (node (node (lf 97316510998665) (lf 139651667558428) (lf 97316510998665) (lf 97316510998665)) (node (lf 134152566636692) (lf 1004384090159480844) (lf 134152566636692) (lf 134152566636692)) (node (lf 1597603) (lf 16375873592) (lf 1597603) (lf 1597603)) (lf 123157785894970)) (node (node (lf 2080612379) (lf 6715425583125804515368) (lf 2080612379) (lf 2080612379)) (node (lf 7822338331541218279556) (lf 950350791846445092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 909393) (lf 6715389541134645952528))) (node (node (node (lf 1105927) (lf 918817891967942680) (lf 1105927) (lf 1105927)) (node (lf 31339370061861) (lf 954873077803057198) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912858316945) (lf 7674485120582419595272) (lf 114912858316945) (lf 114912858316945)) (lf 3162407)) (node (node (lf 774698310208405636) (lf 136350984929308) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049777679) (lf 139651668508748) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810643) (lf 129753110659086) (lf 1810643) (lf 1810643)) (lf 107212584484888)) (node (node (lf 10403111059) (lf 1144006674932367390) (lf 10403111059) (lf 10403111059)) (node (lf 1405154423445291048) (lf 134154579705868) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2023655) (lf 129753378390052) (lf 2023655) (lf 2023655)) (lf 17047249088)) (node (node (lf 88521357615247) (lf 927847087629516840) (lf 88521357615247) (lf 88521357615247)) (node (lf 14027399367) (lf 1004399485067329574) (lf 14027399367) (lf 14027399367)) (lf 1117027414004498612) (lf 1144013271062708240))) (node (node (node (lf 40133852274697) (lf 900825488791502872) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 7379535397975390371892) (lf 1400875) (lf 1400875)) (node (lf 1990867) (lf 7674611221371986198536) (lf 1990867) (lf 1990867)) (lf 3309875)) (node (node (lf 113810124955787) (lf 123157382332444) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318323159184) (lf 139653010751560) (lf 97318323159184) (lf 97318323159184)) (node (lf 778319) (lf 8781587005880947834894) (lf 778319) (lf 778319)) (lf 116561319460892)) (node (node (lf 954862087250813074) (lf 7527091324072197799966) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3557138461) (lf 116009215361044) (lf 3557138461) (lf 3557138461)) (node (lf 126459139653800) (lf 1071986464827228198) (lf 126459139653800) (lf 126459139653800)) (lf 711647907975233552)) (node (node (lf 864779649745617040) (lf 864790096044785708) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 42336231399437) (lf 122606955462698) (lf 42336231399437) (lf 42336231399437)) (lf 17114816747) (lf 136352327925776)))) (node (node (node (node (lf 1138823) (lf 123155503087640) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 1117002670293975084) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707854109071898083468) (lf 116010422566962) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3244301)) (node (node (lf 7379454317793767399556) (lf 105563719712796) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288703013) (lf 123158188703798) (lf 3288703013) (lf 3288703013)) (node (lf 1777815) (lf 7674512144379207122956) (lf 1777815) (lf 1777815)) (lf 3440975)) (node (node (lf 10035389090457605734408) (lf 113262583201820) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3557187605) (lf 1004399483054063624) (lf 3557187605) (lf 3557187605)) (node (lf 1990885) (lf 90170691354660) (lf 1990885) (lf 1990885)) (lf 17046986798)) (node (node (lf 10330573028832560988168) (lf 139654621020190) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953460897) (lf 122607358967856) (lf 12953460897) (lf 12953460897)) (lf 1067481769849749676) (lf 1116979578670399504))) (node (node (node (lf 2483200005) (lf 7527028270378879615000) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 136351656099886) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523156041) (lf 130857723224174) (lf 44535523156041) (lf 44535523156041)) (lf 3391773)) (node (node (lf 24740957921293) (lf 123156576927772) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693907596) (lf 1008919578711539770) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564368585) (lf 1098975075497279500) (lf 14564368585) (lf 14564368585)) (lf 3252619)) (node (node (lf 114910844559501) (lf 139651801792540) (lf 114910844559501) (lf 114910844559501)) (node (lf 11437512780695877238806) (lf 950350790235832332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2007269) (lf 747687701855387684) (lf 2007269) (lf 2007269)) (lf 109964049014856)) (node (node (lf 10671579275) (lf 7527082322370501181480) (lf 10671579275) (lf 10671579275)) (node (lf 1630279) (lf 950356289404665892) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 1144008873016131600))) (node (node (node (lf 9597689991) (lf 864790094702608408) (lf 9597689991) (lf 9597689991)) (node (lf 10920724719606218145800) (lf 927853678659469358) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 123709085556937) (lf 8781316786604770230280) (lf 123709085556937) (lf 123709085556937)) (lf 3162411)) (node (node (lf 918828891447050372) (lf 102258474074140) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189365777) (lf 139651802726478) (lf 26941189365777) (lf 26941189365777)) (node (lf 1827027) (lf 1062939681542668302) (lf 1827027) (lf 1827027)) (lf 107212987154460)) (node (node (lf 29139004497941) (lf 1144008873955655710) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 1004393985898496014) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 6494019617145101828134) (lf 16040911015) (lf 16040911015)) (lf 139651802751054)) (node (node (lf 10671546511) (lf 1117002670025539624) (lf 10671546511) (lf 10671546511)) (node (lf 13490495625) (lf 950367284655325222) (lf 13490495625) (lf 13490495625)) (lf 16712130803) (lf 7600878292670588829712))) (node (node (node (lf 79791760605864921497911300) (lf 123158188458008) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 1116994974249336884) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544182333624451366932) (lf 1062946278209880072) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3277113)) (node (node (lf 927828394321764490) (lf 105565330522140) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1466419) (lf 139654621397068) (lf 1466419) (lf 1466419)) (node (lf 2089183) (lf 87970862792724) (lf 2089183) (lf 2089183)) (lf 17047248924)) (node (node (lf 2080579607) (lf 1008908581716049950) (lf 2080579607) (lf 2080579607)) (node (lf 1423169371576303644) (lf 1004399483859370004) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 16040960235) (lf 129753781043242) (lf 16040960235) (lf 16040960235)) (lf 810727101253779472)) (node (node (lf 1008911880453030032) (lf 6863008545114027376684) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1495239061920055308) (lf 129757338746922) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1144052310303654074) (lf 1144024266179149840)))) (node (node (node (node (lf 1204363) (lf 711652307095502872) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 1117005968828907564) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644900102929432590) (lf 116011630624824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3408145)) (node (node (lf 2885804043) (lf 136350045290524) (lf 2885804043) (lf 2885804043)) (node (lf 97318390292645) (lf 1144030865799151670) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827015) (lf 6272631652368769122316) (lf 1827015) (lf 1827015)) (lf 3391829)) (node (node (lf 114908697059469) (lf 17047224348) (lf 114908697059469) (lf 114908697059469)) (node (lf 3557072917) (lf 950373879711924232) (lf 3557072917) (lf 3557072917)) (node (lf 1990887) (lf 129753513459750) (lf 1990887) (lf 1990887)) (lf 105565197197364)) (node (node (lf 88520954912905) (lf 810740295393460264) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630403) (lf 116012436684880) (lf 1630403) (lf 1630403)) (lf 140203773485263) (lf 6862945479326081286160))) (node (node (node (lf 11074084997) (lf 6641602569237720039448) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 123157785034798) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523123217) (lf 720652915320127496) (lf 44535523123217) (lf 44535523123217)) (lf 3408159)) (node (node (lf 81000834017446539126980612) (lf 819749693805658140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 139653010636858) (lf 26941189349391) (lf 26941189349391)) (node (lf 16711950553) (lf 1071986463082397708) (lf 16711950553) (lf 16711950553)) (lf 3416479)) (node (node (lf 114910844690577) (lf 16644833308) (lf 114910844690577) (lf 114910844690577)) (node (lf 12282290327) (lf 1004399483322499084) (lf 12282290327) (lf 12282290327)) (node (lf 15906676933) (lf 765702100364902436) (lf 15906676933) (lf 15906676933)) (lf 113262583898190)) (node (node (lf 837756402512576650) (lf 864791195287994408) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13893165191) (lf 1004417077119418404) (lf 13893165191) (lf 13893165191)) (lf 9224480056519836713138) (lf 927820693310390288))) (node (node (node (lf 10134610055) (lf 7527091320773662916632) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824393) (lf 139651801792558) (lf 97318121824393) (lf 97318121824393)) (node (lf 1008921229322191048) (lf 6272631650169745866760) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3457327)) (node (node (lf 43432789811215) (lf 116553870065692) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288702993) (lf 16644833472) (lf 3288702993) (lf 3288702993)) (node (lf 2056403) (lf 6494019603950962294798) (lf 2056403) (lf 2056403)) (lf 107214463729692)) (node (node (lf 83417800140907063963435012) (lf 927828389891784734) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550758555) (lf 1004399483456716814) (lf 12550758555) (lf 12550758555)) (node (lf 16711999657) (lf 1062946280223146022) (lf 16711999657) (lf 16711999657)) (lf 684626310076760080)) (node (node (lf 123705863954585) (lf 1144027566324695080) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 1071972720931880998) (lf 1663051) (lf 1663051)) (lf 17114783987) (lf 7600896307069098344464))) (node (node (node (lf 92919001325703) (lf 1144024266716020760) (lf 92919001325703) (lf 92919001325703)) (node (lf 129205167022219) (lf 954868686199095348) (lf 129205167022219) (lf 129205167022219)) (node (lf 8117540287063797563540) (lf 8781532959386884407304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3309885)) (node (node (lf 9346855575561) (lf 954863182198259740) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 139654621462612) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1013431976714764496) (lf 8781388850795878055956) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 107215269904414)) (node (node (lf 10671562903) (lf 918839887703670814) (lf 10671562903) (lf 10671562903)) (node (lf 12953510047) (lf 950373880517230612) (lf 12953510047) (lf 12953510047)) (node (lf 16846282987) (lf 936845484885475376) (lf 16846282987) (lf 16846282987)) (lf 918813493921284112)) (node (node (lf 417827) (lf 7379535393577343860780) (lf 417827) (lf 417827)) (node (lf 130305886871749) (lf 950357389721616432) (lf 130305886871749) (lf 130305886871749)) (lf 1148555360443678942) (lf 1144030863249014800))))) (node (node (node (node (node (lf 155659) (lf 774702701744455704) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 900825490133680172) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 1004410480854859824) (lf 130305886822541) (lf 130305886822541)) (lf 3318163)) (node (node (lf 110511187435657) (lf 139654620971032) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578863022218) (lf 139653010587700) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 680007) (lf 720654015100207116) (lf 680007) (lf 680007)) (lf 3457353)) (node (node (lf 44533509398543) (lf 900822184887795740) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929061901273753084066) (lf 950340894362599432) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 843877) (lf 1062946279015186452) (lf 843877) (lf 843877)) (lf 98966985670702)) (node (node (lf 12282159239) (lf 139650862923806) (lf 12282159239) (lf 12282159239)) (node (lf 17114292383) (lf 116009483894820) (lf 17114292383) (lf 17114292383)) (node (lf 9224444023324234301610) (lf 936846584397103154) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 139647640633360))) (node (node (node (lf 7158066364012550996100) (lf 7600770210677578252312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 819754091852234798) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 16376291384) (lf 131405532684431) (lf 131405532684431)) (lf 3293461)) (node (node (lf 10403045515) (lf 819747494782369820) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125901) (lf 954868686601748538) (lf 130303739125901) (lf 130303739125901)) (node (lf 2023575) (lf 8781397853597086302220) (lf 2023575) (lf 2023575)) (lf 3359067)) (node (node (lf 114909770817679) (lf 954875276826345500) (lf 114909770817679) (lf 114909770817679)) (node (lf 99517749035156) (lf 1071979315988381704) (lf 99517749035156) (lf 99517749035156)) (node (lf 1925283) (lf 97867272749106) (lf 1925283) (lf 1925283)) (lf 139651064447030)) (node (node (lf 972865490711134344) (lf 927833887449923624) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 125908377247941) (lf 130856044986478) (lf 125908377247941) (lf 125908377247941)) (lf 139654017663182) (lf 1144006673992843280))) (node (node (node (lf 11074183301) (lf 837753097467314200) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061863) (lf 15033958446) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436416017) (lf 8781280757807751200776) (lf 5436416017) (lf 5436416017)) (lf 3195173)) (node (node (lf 112709673787525) (lf 927836086473162780) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841409253391) (lf 954875284074168396) (lf 25841409253391) (lf 25841409253391)) (node (lf 680011) (lf 792721504877281294) (lf 680011) (lf 680011)) (lf 105564056190992)) (node (node (lf 10134659219) (lf 6862945487022662680606) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 129756533194764) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892455) (lf 7231925407792333471780) (lf 1892455) (lf 1892455)) (lf 15033983168)) (node (node (lf 1288081172555055126) (lf 7822257249148155150376) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 12101460469257547055112) (lf 950352991003951142) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 136905641074869) (lf 864790094165737488))) (node (node (node (lf 7305658333200028598407) (lf 1008908581313396760) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 17047683118) (lf 11342749833) (lf 11342749833)) (node (lf 696403) (lf 747672308692598792) (lf 696403) (lf 696403)) (lf 3162419)) (node (node (lf 113809185431691) (lf 837768490630152220) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751766673) (lf 1008919579651063880) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305045) (lf 1071934784022183950) (lf 15101305045) (lf 15101305045)) (lf 112163272884252)) (node (node (lf 117110136283269) (lf 1116991674238009374) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959791645) (lf 129757338517518) (lf 3959791645) (lf 3959791645)) (node (lf 16711753897) (lf 134151559118886) (lf 16711753897) (lf 16711753897)) (lf 6862873421732043227152)) (node (node (lf 123705863905425) (lf 837764092583591980) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893197963) (lf 1004399485335765034) (lf 13893197963) (lf 13893197963)) (lf 16712114393) (lf 918839886764146704)))) (node (node (node (node (lf 1204357) (lf 837753097467166744) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 123158188621868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707800064226900869260) (lf 1071979318672736304) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3293449)) (node (node (lf 7379454313395251101828) (lf 810734797835190300) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3020251173) (lf 1008908583326662710) (lf 3020251173) (lf 3020251173)) (node (lf 1827033) (lf 7674485122781442850828) (lf 1827033) (lf 1827033)) (lf 3457357)) (node (node (lf 44533509398537) (lf 139650459451420) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 950350789967396872) (lf 1482805) (lf 1482805)) (node (lf 942187) (lf 1062957274131628052) (lf 942187) (lf 942187)) (lf 116561319460910)) (node (node (lf 10330428896601853558792) (lf 1144030864188538910) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139650863153310) (lf 116009886548010) (lf 139650863153310) (lf 139650863153310)) (lf 130307833233580) (lf 864777999537651728))) (node (node (node (lf 2483101701) (lf 6715371531134182948888) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 136351521865774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 129756533751888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3473689)) (node (node (lf 13624500363) (lf 918826688060915740) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 1008916280176607290) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385241) (lf 1098971776962347020) (lf 5973385241) (lf 5973385241)) (lf 3441009)) (node (node (lf 114908697043081) (lf 954876376337989660) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 116009215295500) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 129755526725700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 123158390063162)) (node (node (lf 3959660571) (lf 6862999535715749363752) (lf 3959660571) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 1004393987374891044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909361) (lf 6862963493724590800912))) (node (node (node (lf 1006706695) (lf 927825091356901400) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 123158724673582) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573321) (lf 7231790284410349322248) (lf 123709085573321) (lf 123709085573321)) (lf 3211559)) (node (node (lf 918813498284261508) (lf 139649519812636) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142049619144025096206) (lf 954876383585796174) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1810635) (lf 134151157170190) (lf 1810635) (lf 1810635)) (lf 105564056256536)) (node (node (lf 12013756563) (lf 6641602572536254922782) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423445291032) (lf 134155385012236) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1892551) (lf 1062963872275234852) (lf 1892551) (lf 1892551)) (lf 139651400097864)) (node (node (lf 10805829787) (lf 123158188589096) (lf 10805829787) (lf 10805829787)) (node (lf 13490512009) (lf 950357389050527782) (lf 13490512009) (lf 13490512009)) (lf 9150688575524852891828) (lf 6863008529720864587792))) (node (node (node (lf 40134926016521) (lf 918839887301017624) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 7527109350565335220276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728659) (lf 1062942979674947592) (lf 1728659) (lf 1728659)) (lf 3424567)) (node (node (lf 711647915559436422) (lf 136351521865756) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105564995944592) (lf 1008919579919499340) (lf 105564995944592) (lf 105564995944592)) (node (lf 778271) (lf 1071986463216615438) (lf 778271) (lf 778271)) (lf 15033720860)) (node (node (lf 954862087049461892) (lf 1144014371513876510) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 434221) (lf 950349691261059092) (lf 434221) (lf 434221)) (node (lf 136354878521512) (lf 7674638261661448142890) (lf 136354878521512) (lf 136354878521512)) (lf 756683904920027152)) (node (node (lf 1008894837821472912) (lf 7379508371979579588652) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388872717) (lf 950367284923760682) (lf 44535388872717) (lf 44535388872717)) (lf 17114816699) (lf 139650862809104)))) (node (node (node (node (lf 1204359) (lf 136349642620952) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 1144024268058198060) (lf 99517145063557) (lf 99517145063557)) (node (lf 100949364644900102929465414) (lf 122607492333618) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3293453)) (node (node (lf 1138699) (lf 927828389891653660) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 136352328237110) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728711) (lf 792721504743063564) (lf 1728711) (lf 1728711)) (lf 3457359)) (node (node (lf 79724190736521) (lf 116561118134300) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639461) (lf 950357387037261832) (lf 3825639461) (lf 3825639461)) (node (lf 1876163) (lf 129753379242020) (lf 1876163) (lf 1876163)) (lf 17047248942)) (node (node (lf 10330573028832560971784) (lf 6862963506918730334248) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953452704) (lf 14161281080) (lf 12953452704) (lf 12953452704)) (lf 130307430383788) (lf 1144001176434622480))) (node (node (node (lf 4630814725) (lf 7600815246673852039192) (lf 4630814725) (lf 4630814725)) (node (lf 819747502366670982) (lf 139650190983214) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436465229) (lf 16376496339) (lf 5436465229) (lf 5436465229)) (lf 3440925)) (node (node (lf 42333143965709) (lf 136350716461084) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 1008922877246472250) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711885013) (lf 129751767777292) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 97317584773257) (lf 123159530078236) (lf 97317584773257) (lf 97317584773257)) (node (lf 12282388647) (lf 950352989259120652) (lf 12282388647) (lf 12282388647)) (node (lf 1876165) (lf 7674593222366639472676) (lf 1876165) (lf 1876165)) (lf 109964250579016)) (node (node (lf 12550660251) (lf 1008905283852206120) (lf 12550660251) (lf 12550660251)) (node (lf 5302198343) (lf 1004399484933111844) (lf 5302198343) (lf 5302198343)) (lf 16846332147) (lf 810727101253926928))) (node (node (node (lf 10134560903) (lf 1116991673835356184) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 139651667558446) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724066449) (lf 792721504474628104) (lf 114912724066449) (lf 114912724066449)) (lf 3195179)) (node (node (lf 918828891648401540) (lf 12885278748) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189333009) (lf 123159530963028) (lf 26941189333009) (lf 26941189333009)) (node (lf 2056415) (lf 6494001589552452780046) (lf 2056415) (lf 2056415)) (lf 92369915805724)) (node (node (lf 46731190542357) (lf 837756396002197534) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840811) (lf 950352989393338382) (lf 3959840811) (lf 3959840811)) (node (lf 16577781927) (lf 6567833615037838524454) (lf 16577781927) (lf 16577781927)) (lf 139652205404244)) (node (node (lf 8191075032088930599054) (lf 1144024267789762600) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14564335817) (lf 950373881725190182) (lf 14564335817) (lf 14564335817)) (lf 17114800375) (lf 1116992772810129424))) (node (node (node (lf 79791760605869319544422404) (lf 136352327991320) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102815948431499) (lf 1144016572013559860) (lf 102815948431499) (lf 102815948431499)) (node (lf 1531272257522515988) (lf 7674647250169005228040) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3309881)) (node (node (lf 927828394321764486) (lf 900819985864507420) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 32439284441139) (lf 1144030867409764430) (lf 32439284441139) (lf 32439284441139)) (node (lf 1826975) (lf 134151157219348) (lf 1826975) (lf 1826975)) (lf 810737553727979550)) (node (node (lf 3691192343) (lf 1116994972772941854) (lf 3691192343) (lf 3691192343)) (node (lf 12953542839) (lf 950357387842568212) (lf 12953542839) (lf 12953542839)) (node (lf 16846266603) (lf 134156257673258) (lf 16846266603) (lf 16846266603)) (lf 819734300642738192)) (node (node (lf 303139) (lf 7527091331768779194412) (lf 303139) (lf 303139)) (node (lf 114912724082885) (lf 1071972721200316458) (lf 114912724082885) (lf 114912724082885)) (lf 17114816759) (lf 7600977371862391160848)))) (node (node (node (node (lf 1335435) (lf 6715326495137909162008) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 1144027566593130540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 131405666967755) (lf 15839420472) (lf 131405666967755) (lf 131405666967755)) (lf 3440913)) (node (node (lf 9597722763) (lf 139648580173852) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 139653010604086) (lf 97318390292621) (lf 97318390292621)) (node (lf 2023647) (lf 6493992581253686394892) (lf 2023647) (lf 2023647)) (lf 3424597)) (node (node (lf 88520417992841) (lf 954873077803057180) (lf 88520417992841) (lf 88520417992841)) (node (lf 99517816152213) (lf 1004417075240370184) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892547) (lf 792727003643379754) (lf 1892547) (lf 1892547)) (lf 107215270084660)) (node (node (lf 720660063086346376) (lf 819747494782418984) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663171) (lf 122609506451536) (lf 1663171) (lf 1663171)) (lf 140203773452495) (lf 864783497095872528))) (node (node (node (lf 13221568645) (lf 6862963498122637312024) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 136351924568110) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 6051162634893771505672) (lf 5436465169) (lf 5436465169)) (lf 3440927)) (node (node (lf 95117487743115) (lf 837764092583575580) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060971) (lf 139654621249594) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101272217) (lf 134156257427468) (lf 15101272217) (lf 15101272217)) (lf 3383707)) (node (node (lf 7674638247921714299016) (lf 17047486492) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16577388711) (lf 950357387305697292) (lf 16577388711) (lf 16577388711)) (node (lf 15906676901) (lf 1062942981553995812) (lf 15906676901) (lf 15906676901)) (lf 113262785462350)) (node (node (lf 1946329101) (lf 1116992774420742184) (lf 1946329101) (lf 1946329101)) (node (lf 8486430125394151096454) (lf 129756533391396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905641320661) (lf 123154966364176))) (node (node (node (lf 11208351879) (lf 1116992773347000344) (lf 11208351879) (lf 11208351879)) (node (lf 11879653543) (lf 123159530078254) (lf 11879653543) (lf 11879653543)) (node (lf 941365585509941392) (lf 6567779555349635563528) (lf 941365585509941392) (lf 941365585509941392)) (lf 3522863)) (node (node (lf 43433863553039) (lf 15032762396) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288670225) (lf 17047486656) (lf 3288670225) (lf 3288670225)) (node (lf 1728667) (lf 1062942980077600782) (lf 1728667) (lf 1728667)) (lf 100066497314844)) (node (node (lf 99516071190675) (lf 136350045421598) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845856939) (lf 950357387439915022) (lf 16845856939) (lf 16845856939)) (node (lf 15503794345) (lf 801731996895559718) (lf 15503794345) (lf 15503794345)) (lf 5829855753602429288464)) (node (node (lf 106113677910161) (lf 139653010489384) (lf 106113677910161) (lf 106113677910161)) (node (lf 5302231115) (lf 1071979318001647654) (lf 5302231115) (lf 5302231115)) (lf 16577880247) (lf 7822257235954015617040))) (node (node (node (lf 110511187370119) (lf 1144026465739309080) (lf 110511187370119) (lf 110511187370119)) (node (lf 837764100167843978) (lf 123158188687412) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9003002018649834406036) (lf 1062963870396186632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567)) (node (node (lf 26939175854093) (lf 123157516566556) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816619602099) (lf 17047683296) (lf 102816619602099) (lf 102816619602099)) (node (lf 8302034753247350751392) (lf 1098968478964285460) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 139651064250398)) (node (node (lf 10268893319) (lf 927847086958428190) (lf 10268893319) (lf 10268893319)) (node (lf 17114341559) (lf 129756533260308) (lf 17114341559) (lf 17114341559)) (node (lf 16040943819) (lf 129754183696432) (lf 16040943819) (lf 16040943819)) (lf 927820693310242832)) (node (node (lf 1351843) (lf 7527109346167288709164) (lf 1351843) (lf 1351843)) (node (lf 130305886871693) (lf 1004400585250062384) (lf 130305886871693) (lf 130305886871693)) (lf 3187075) (lf 139653010292752))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 83565970948120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 918839888643194924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306960629901) (lf 129756533489712) (lf 130306960629901) (lf 130306960629901)) (lf 3547567)) (node (node (lf 110512261243017) (lf 756691601501437980) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 139654621200436) (lf 1417261) (lf 1417261)) (node (lf 581655) (lf 6051171644292049518604) (lf 581655) (lf 581655)) (lf 3539273)) (node (node (lf 26939175837705) (lf 954865381221548060) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 116009215262728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 876645) (lf 801722101290909716) (lf 876645) (lf 876645)) (lf 107214866432046)) (node (node (lf 6715326495144419672198) (lf 1117005967889383454) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114259615) (lf 122606553661476) (lf 17114259615) (lf 17114259615)) (node (lf 130307900154029) (lf 1062963874422718532) (lf 130307900154029) (lf 130307900154029)) (lf 6198817656675055681552))) (node (node (node (lf 1089541) (lf 1144001176971493400) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 837768490630152238) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297862) (lf 16376389688) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3375385)) (node (node (lf 11476787339) (lf 837761893560287260) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 123158188736570) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002143725928598) (lf 6494019602851450667020) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3391835)) (node (node (lf 114910844559503) (lf 123158993141788) (lf 114910844559503) (lf 114910844559503)) (node (lf 134152566751396) (lf 1004380791624548364) (lf 134152566751396) (lf 134152566751396)) (node (lf 1990851) (lf 134152365277234) (lf 1990851) (lf 1990851)) (lf 107215270133818)) (node (node (lf 972865490711117960) (lf 136350716510248) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 117111747289221) (lf 130856850292846) (lf 117111747289221) (lf 117111747289221)) (lf 139654017630414) (lf 774698303832293392))) (node (node (node (lf 13221666949) (lf 105563317190680) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 16644571182) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858317001) (lf 720654014831771656) (lf 114912858317001) (lf 114912858317001)) (lf 3260709)) (node (node (lf 112711552868493) (lf 954857684640038940) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810471) (lf 123158994092108) (lf 61026049810471) (lf 61026049810471)) (node (lf 614427) (lf 801728704132038670) (lf 614427) (lf 614427)) (lf 107215269789712)) (node (node (lf 10403094675) (lf 7379454321087469649950) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 129757338501132) (lf 31339638497305) (lf 31339638497305)) (node (lf 7449927719) (lf 1098976176619536420) (lf 7449927719) (lf 7449927719)) (lf 16644595904)) (node (node (lf 1288081172555055118) (lf 1008908582387138600) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12101460473106039095304) (lf 1004396186532397094) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 134705544077493) (lf 7600869285471334072336))) (node (node (node (lf 1122313) (lf 1116994972370288664) (lf 1122313) (lf 1122313)) (node (lf 11879653513) (lf 6863008549512073887796) (lf 11879653513) (lf 11879653513)) (node (lf 1745107) (lf 7674593206973476683784) (lf 1745107) (lf 1745107)) (lf 3195187)) (node (node (lf 113809185431687) (lf 105565196288028) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751733905) (lf 1117009269242888264) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101305037) (lf 8781532962685419290638) (lf 15101305037) (lf 15101305037)) (lf 113262784528412)) (node (node (lf 810731505810817156) (lf 1144013272002232350) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 483373) (lf 1071972719321268238) (lf 483373) (lf 483373)) (node (lf 136354878750920) (lf 8781532975879558823974) (lf 136354878750920) (lf 136354878750920)) (lf 864774701002719248)) (node (node (lf 123708011454617) (lf 105564659367980) (lf 123708011454617) (lf 123708011454617)) (node (lf 8634004080183119200394) (lf 950357389318963242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136905708437720) (lf 927847086018904080)))) (node (node (node (node (lf 1335429) (lf 105563317043224) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 136352328155180) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132620) (lf 134154580000816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3178765)) (node (node (lf 7379454317793297612932) (lf 819741997224149020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 1116994974383554614) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777863) (lf 1062927586780364812) (lf 1777863) (lf 1777863)) (lf 3359055)) (node (node (lf 10035389090457605750796) (lf 109964048269340) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825639475) (lf 950352988990685192) (lf 3825639475) (lf 3825639475)) (node (lf 1892581) (lf 1062963871201493012) (lf 1892581) (lf 1892581)) (lf 15033720878)) (node (node (lf 10330573011789929414664) (lf 136354475524126) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139650863120542) (lf 122606956314666) (lf 139650863120542) (lf 139650863120542)) (lf 1067481769849749676) (lf 7526983229984559317008))) (node (node (node (lf 1409392645) (lf 6862945483724127797272) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 139650056749102) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 1071979320820219984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3522841)) (node (node (lf 7453250302387237781643) (lf 927833887449874460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 792728653582860428) (lf 7822338323837052616762) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973286937) (lf 7674638245168773726220) (lf 5973286937) (lf 5973286937)) (lf 3457393)) (node (node (lf 97317584773261) (lf 123159127375900) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339772796967) (lf 950349690724188172) (lf 31339772796967) (lf 31339772796967)) (node (lf 6778560549) (lf 16376496288) (lf 6778560549) (lf 6778560549)) (lf 136352529596474)) (node (node (lf 3959676955) (lf 864790095776350248) (lf 3959676955) (lf 3959676955)) (node (lf 8412670170696942895236) (lf 950352990869733412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 663601) (lf 864785696119160848))) (node (node (node (lf 2617319431) (lf 139648177651736) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 136352864206894) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858284177) (lf 7674512142180183867400) (lf 114912858284177) (lf 114912858284177)) (lf 3227943)) (node (node (lf 7527046280383705464964) (lf 98959536537628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328842871013425166) (lf 123159128309838) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 2056413) (lf 6272631653468280750094) (lf 2056413) (lf 2056413)) (lf 107215269855256)) (node (node (lf 7748434236364146507923) (lf 6862963501421172195358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445192728) (lf 950340894765252622) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1892519) (lf 8781587017975575740452) (lf 1892519) (lf 1892519)) (lf 136353133649996)) (node (node (lf 10805829783) (lf 136352328122408) (lf 10805829783) (lf 10805829783)) (node (lf 14027399365) (lf 116009617260582) (lf 14027399365) (lf 14027399365)) (lf 1103514964915290292) (lf 864791193677381648))) (node (node (node (lf 40134926082057) (lf 927847086555775000) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267570048622626) (lf 7600896326860307644468) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1744981) (lf 792708304966385672) (lf 1744981) (lf 1744981)) (lf 3178809)) (node (node (lf 7600770206283894702214) (lf 139650056749084) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105564995911824) (lf 1144030867275546700) (lf 105564995911824) (lf 105564995911824)) (node (lf 1843423) (lf 738678309751390228) (lf 1843423) (lf 1843423)) (lf 15033983004)) (node (node (lf 954862087250813060) (lf 7600896314765679738910) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 434205) (lf 950352989795991572) (lf 434205) (lf 434205)) (node (lf 136354744303784) (lf 1062946280491581482) (lf 136354744303784) (lf 136354744303784)) (lf 774698303697944592)) (node (node (lf 1008911880453079192) (lf 7600869300864496861228) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1495239061920104516) (lf 950373881993625642) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16846315707) (lf 7527172381168909221904)))) (node (node (node (node (lf 1335431) (lf 139648177504280) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 1117004869317263404) (lf 125906229469349) (lf 125906229469349)) (node (lf 100948774286038799349235726) (lf 129756533506098) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3162383)) (node (node (lf 1006739467) (lf 954849988058529820) (lf 1006739467) (lf 1006739467)) (node (lf 3288702989) (lf 139650863120438) (lf 3288702989) (lf 3288702989)) (node (lf 2023635) (lf 129753110642700) (lf 2023635) (lf 2023635)) (lf 3539279)) (node (node (lf 88520417992845) (lf 15033958428) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825639445) (lf 116007603994632) (lf 3825639445) (lf 3825639445)) (node (lf 1876131) (lf 134151425753124) (lf 1876131) (lf 1876131)) (lf 819754099167117364)) (node (node (lf 88520954929301) (lf 864785697729773608) (lf 88520954929301) (lf 88520954929301)) (node (lf 565315) (lf 14966587448) (lf 565315) (lf 565315)) (lf 1957999) (lf 756683905322778640))) (node (node (node (lf 9463472261) (lf 1116985076765491224) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981128999074) (lf 105565598990382) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535523155985) (lf 16376496351) (lf 44535523155985) (lf 44535523155985)) (lf 3522845)) (node (node (lf 42334217805837) (lf 139649251344412) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 1144030866067587130) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564368537) (lf 1062957273594757132) (lf 14564368537) (lf 14564368537)) (lf 3187075)) (node (node (lf 114909770817673) (lf 136353669611548) (lf 114909770817673) (lf 114909770817673)) (node (lf 12282388631) (lf 1004396184787566604) (lf 12282388631) (lf 12282388631)) (node (lf 1876133) (lf 1062940782530707492) (lf 1876133) (lf 1876133)) (lf 112163072270412)) (node (node (lf 12550627475) (lf 1144013272673321000) (lf 12550627475) (lf 12550627475)) (node (lf 13893181639) (lf 116009483042852) (lf 13893181639) (lf 13893181639)) (lf 16443662515) (lf 105562780319760))) (node (node (node (lf 11208302727) (lf 1144013271599579160) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 954876376337989678) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085556881) (lf 87970057486344) (lf 123709085556881) (lf 123709085556881)) (lf 3244331)) (node (node (lf 1171471) (lf 112155286683676) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 136353670496340) (lf 3288719401) (lf 3288719401)) (node (lf 1826971) (lf 1062940781054312462) (lf 1826971) (lf 1826971)) (lf 107213658325020)) (node (node (lf 46732801155093) (lf 105563719843870) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824107) (lf 1004396184921784334) (lf 12550824107) (lf 12550824107)) (node (lf 15503777959) (lf 792724797640802342) (lf 15503777959) (lf 15503777959)) (lf 17047486659)) (node (node (lf 88521357598865) (lf 1117004869048827944) (lf 88521357598865) (lf 88521357598865)) (node (lf 14027399305) (lf 129756533407782) (lf 14027399305) (lf 14027399305)) (lf 16712130791) (lf 1144014370574352400))) (node (node (node (lf 84122371432583) (lf 139650862874648) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167038635) (lf 900825490670551092) (lf 129205167038635) (lf 129205167038635)) (node (lf 134704470204565) (lf 936823494652919816) (lf 134704470204565) (lf 134704470204565)) (lf 3178813)) (node (node (lf 927828394254614662) (lf 918834384642424860) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92484965266054652776169490) (lf 139653010800718) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709890896033) (lf 6567779561946705330196) (lf 123709890896033) (lf 123709890896033)) (lf 878304192522305566)) (node (node (lf 3691241495) (lf 1144016570537164830) (lf 3691241495) (lf 3691241495)) (node (lf 12953542815) (lf 116008409301012) (lf 12953542815) (lf 12953542815)) (node (lf 15906726091) (lf 801737494453698608) (lf 15906726091) (lf 15906726091)) (lf 837748699420655632)) (node (node (lf 319523) (lf 1144014372453400620) (lf 319523) (lf 319523)) (node (lf 130306155323595) (lf 1071979318270083114) (lf 130306155323595) (lf 130306155323595)) (lf 17114816751) (lf 1117004867438215184)))) (node (node (node (node (lf 1597579) (lf 6862900447727854010392) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 1144030865128063020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912858300559) (lf 15839518776) (lf 114912858300559) (lf 114912858300559)) (lf 3457297)) (node (node (lf 10403029131) (lf 774711497837576220) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577771) (lf 900825491073204282) (lf 130304007577771) (lf 130304007577771)) (node (lf 1826967) (lf 6567779557548658819084) (lf 1826967) (lf 1826967)) (lf 3473749)) (node (node (lf 97316511015049) (lf 123158724673564) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573477) (lf 129756533161992) (lf 134702322573477) (lf 134702322573477)) (node (lf 1892515) (lf 129753781895210) (lf 1892515) (lf 1892515)) (lf 123157383241780)) (node (node (lf 7969714099905612644488) (lf 837761893560336424) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613893) (lf 15839420576) (lf 1613893) (lf 1613893)) (lf 1144045712696983758) (lf 7379454313390888255504))) (node (node (node (lf 10000375941) (lf 864785696656031768) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 139650459451438) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448841) (lf 6272523563778688778248) (lf 5436448841) (lf 5436448841)) (lf 3473695)) (node (node (lf 112709673787531) (lf 105564659351580) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189316623) (lf 123158725656648) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711885001) (lf 720657313769357326) (lf 16711885001) (lf 16711885001)) (lf 107212047613968)) (node (node (lf 7674638256168252850312) (lf 17047683100) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107986125593821334) (lf 116007872430092) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16443547845) (lf 7674638258362913259556) (lf 16443547845) (lf 16443547845)) (lf 116561118781524)) (node (node (lf 1279038238836817932) (lf 1144014372184965160) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 129757338697764) (lf 1646665) (lf 1646665)) (lf 136905641320629) (lf 136349105897488))) (node (node (node (lf 13355835527) (lf 1144014371111223320) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 136353669611566) (lf 11342766217) (lf 11342766217)) (node (lf 1008921229322190992) (lf 738665109437841416) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178801)) (node (node (lf 43433863667727) (lf 16643375132) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215841098488869093392) (lf 17047683264) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2056395) (lf 7674638246268285353998) (lf 2056395) (lf 2056395)) (lf 107214597963804)) (node (node (lf 117108257235091) (lf 139648580304926) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126002723126591642) (lf 116008006647822) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711983305) (lf 1062947379734790182) (lf 16711983305) (lf 16711983305)) (lf 6198790635077291409424)) (node (node (lf 123705863954577) (lf 139654621102120) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893214411) (lf 134154579918886) (lf 13893214411) (lf 13893214411)) (lf 17114783975) (lf 1008908580776525840))) (node (node (node (lf 84122371432581) (lf 1117009266021662744) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578930204834) (lf 136352328220724) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9002984002601856041108) (lf 8781587002582412951560) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375433)) (node (node (lf 44531361898509) (lf 136351656099868) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816485367955) (lf 950336496316022792) (lf 102816485367955) (lf 102816485367955)) (node (lf 1013431976714764448) (lf 1062942980480253972) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 107215269986344)) (node (node (lf 12282175639) (lf 954868684722700318) (lf 12282175639) (lf 12282175639)) (node (lf 17114341535) (lf 129757338566676) (lf 17114341535) (lf 17114341535)) (node (lf 16040943787) (lf 1062963873080541232) (lf 16040943787) (lf 16040943787)) (lf 954842291477118992)) (node (node (lf 1368227) (lf 7822257251347178405932) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 116010288349232) (lf 130306155323589) (lf 130306155323589)) (lf 3219847) (lf 139654620905488))))))
set_option maxRecDepth 524288 in
private def p22294 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199431287a71b7637841a78603042a2782301c6030c4a1e9c6dd8de113ce278c1be89e88c0731dc0fe85370446319c1978df484db31dc3328603041e1e9c3128dbb18ce31ac1a7826d18ea0cbc5128355144e0dd4514426d8cca180c107809500361e9c3128dbb18ce31ac0fc8de1047a07f4708826d06060c24196851b045619342ff86551b7a09c42b88c7e84db19941078213012a006c00587a70c4a36ec6338c6b03f2378411e834f03fa2c6c58e8353037209b432a85ff0c9a08ac570832d18960c1c04e80a90a4217bc62182b309c637942c58c4f09d205b2708c6650c06083c3d386251b76319c2a2854718fe36f600d834f03fa28a46de83031b9b0c24290837d0b4136f600d83750cd30de418385210b41180e04a87a70c4a36ec6338c6b03f237841a789e11b7a0d4c13686570c0619a46e6850b18ee38246fa4dcd812a1e9c63581f91bc218946dd8dbd06a609b432a85ff0c9a0d3c4f08c670cca08f41158ae1189602746e68e11189d373618e8dcd18e9384662187a718d607e41a78de49b7b18943d38dbb0f4e31ac6f0834f13c218946388dbd1beb31d4640c31f19011e9e3d38e0f18cd1e9e6fa8c7703fa1e9c1978c7506ae09f463b87a7065e31d41ab832d1bea07f400d830b0a4209fa3d3cdf51bc218946388e110142029c621813d189603f415f87a69c2337d46f0862518e207f413e82810afe31fc16089e706ea278a707c2590cc938362bc82809c1703f416f4e0983ee0cbc17c4e078c961adc32f82de9bfb14f42c647b598860d3c3128c71189604f407e82bf0f69074e0e980ec9bc337f4143862518e231f41448de08cef160427143b1873210141d846658c4a31c40fe8677050e37f410f8041052e310a317c6b70cc9181e303862e8cef19dc6404e0580be129a701c399076137fe03184a69b9715242b546779b9619dc6fac2a318f937c602e82389bd31ae433046779b9615041a781fd043a087c191831f001601046278c7718ea310c0de81fb1be20dcc33b85fd1bd21994633832f1bcd37c60fe835304f9372e2a0834f03fa31ac0fc8dcb1be2087410f8323063e01046278c7518860d546f24df198fa31ac2a081fd1be20d4c1aa8c75063e374c00682209be30ab46218dcb18d607e41a78df1064637946274dcb98d618946388dbb0576372c02e8c4a9be30ab46218c6b03f215041a781fd044200240228c4f1bca372e635862518e207f46dd82bd0472154c63f434f9bea0d3c0a48dca869f37fc1a783531be1380635b864a9bff0c340fe81f903f631ac63a8c77062e313c640814906ae374a6fec54119010d3e186834f03fa31f429e8221008a372e6e58c4e9bf707f4024854304410d3e1a78df59bea31d2327c6030c9d37d61878c769baf0e6c02f84250aa20ef21a7c30d03fa372c62780451bae31dc6e58c4f061a07f41a78d8f1be716dc640434f9be631ac6e58c4f0292011411e830d0c4a0cb46fa8dd90ca617f4337834f0312059a6fcc58b1bef15d42bb84e29bb318946ec8c709be30c340fe8df09beb0cd46dd4df39b96313c0a4830d03fa0d5c6f8cdd3190137be0fe85410b6e088c00683069bb337646f6cc43055a31f26ecc099051609b2312cc771bb2313c18b86249bd719346eac6b90ca918966ea81fd0c4a095429b821f0012153c11c441384aa07f46f4821f0a1e14442094de98012002c11c85190501379e0a182f69bcb06f404c829106e609b46ef86768c4b31f464085411baa07f43128dcf18d60a446218041043e08f4640854118ce07dc6ec8c4f1baa31dc0fe829118860104111831f18ea050c197835505ee378e1a586650d6e19ba312cdd5190215043128de198d6373e2bc858c8c4b373c6338dd50c4a312c16289e69bb70e640248543075931661cc80490a860eba312cddb18b1181630286249bbf1adc3294ddd8af2163a6edc12305d937666ea81fd008a31f429e8223064632026ebc5370445104e11c80130501103620984cd081937561548c7c8c2b1aa430a4dd38b6e0c226e8c1fd0092150c10f4dcf872631626e6c32f18ed0a0e2c180ad0505372e18b8c769b9315fc140459589ca12c427e45918b2214442ca4ae183f20144162822c8feb18643f8c6bd0c7103d629a856681e703cc00980f48fdf1fc4222843f0fdd1fc63fa87ef086a1fc23fac443087a2b823f7c7f508721fba6e3c2690a6e159a6e2c56704c614c415a4dc38b6e14cc2e44dc1814e15e41424dbf8aa616a62b985a89b7b0a241aa89e48d0b1ac43424dbb98ce31c415c8c6a8adf13bc25c845909f915b62b7850f0ad936e627784670962129a6dbc4ef097613fa6dac4ef08920f7c2144db3819a139c0f84c058afe168a601cc051806129a2dcc3570616148414243598b72080c19c830b06ae0d640574db189e60e3a6d7c35f0be317c42f7852c9b5b0e6423b853f0761209606c88248af715f42bd84e29b5713040d14825903603744124da9898206926d3c6bb0d35369623981bf1b471a7435a86349b4312e4277844d1b3e133427d4d9f876e13bc22684289b3b13bc22984e709f5366e1bc895e8b4f15fc14245a58b4e14642d24d998326189e31c86bd0c4d069e26181a4833b069c249819c9b2f14cc2b34d9589da06ac6c94a7f90ea2a541a18a7e9b2705dc0e24d91813e028c2714d8f82920c1a6c6c03f0199) (ReplayFast.packedGroup 6 0x12e43144e198bb63862162c1ff05890a0e100828288270a6c2094d9d89723672728c1c3098e105a709c3df081d36f609b80908bbf177c6de4e09827e283c25a8e5088e713c41db84a682bf06840d2815f1c690f1627a8e12827f282c09f883f141e0f1450684bf1b3a11cc31c81df12a21a6e25681ab02e613b40aa846508ea382434d413f941e0f1450684bf027e0794728cd9d0c7104fe50783c5141a12fc314863908b20ba409f46399cca227a314c4ef09ce114c27e4473941e0f1450684ef097e227c6ce850308b239921e2ca0f078a12ec50643c59416281444f8a0d0c7220fc037815509de12ac23283c50742281c27384fb0862112450483b5078e1a0435d869b08e90f1603784ab08ca11cc34d86bb0d0218a40c78487078934be1f48d2e8c73227c5028a0b141a13bc2558e6d03b607944a887af05e213b40d582dd088a01b47288e630d7a139c31c84fb0892282406d81c69cdb13bc5028a0b0e0613fc2738a071a5f16441d08d2f1a5a14cc1d44dd99bb21a2a735c5370ad539a60bf81a29ccf37841e1456f89ca227c2ca856f08a639963d782f105ba398e3d78a070b22034405a8cb09cc3076c0d04e5f89ce11242044e2189da05cc0e2468383fa388233ec6b50d0518de33e86369cbb0d1c4f54e5b87420f22062c0c50049396623284729caf05546e64a1b943611345094e558d061ad430e4e53876a0f1a728c67f0c320f1c088811307660ed406b80b5141236d45034e4f8d1e1862726c4c30bcd392e0fe83269c9315342534e478baa179a0cfc327033e0ca2198c63d0cda0cc2706c5310a59364e3d980b5143127d63d580b513e91a16232815108e9067e022821e828313b46c9413f898202140a0813f013a034c021803f07b2128c0cf462d8d0a18b2310c67d0c411a3e35e868e832b0804706418d832a120c0c64e3189de076c7184e458906120419843a388ce0e8a721c0b5086e043a635c46718d51abe35886ae9c83124c25285e6832312b40c840e382f613d40eb81d5034a0684071815d1c69197633e865c8cb71ac432d4e3f816a06fa71ec15502e6373271dc4ef1c6138e621180f29c6f02146d44e3580fe01dc0124e3388ca0e842384e31897a13fa717c5db0bbe14b2716c3111a251a5635886949c5701ac0c9419182aa0642714c2fd067d389e23584e29c4b36440124e238bb2179a710c5370439199e23386668c8319f43204e1f89ce115c27e466d8d6a19b2315c6b50c5538762eb85d30a59386e2f585e90a59386623585e90b7511f623384e908f911e6233847c87470e8c23c4e1788ce11e26fac1490605266631986288c4f189c0c8409382e637d2048c0910012024a4cbc5490a6215aa4cac5bf0b8614b244fc999113e265c1bc83691329385626181a09b77130c6dd4e0f89de383a709c1b301c607526e6c4ad08ca3732708c0fb037d383e25a84e509fd382635d863b038937d627681af038937ce2c88ded816a325a6f4c3c91bc31a6c6ecc6bb0d011a7635a869c9b9b11d40c88dc98d361aec3144dbd8a9217ea6ddc17f034136b606d81109903119c2e0857b0a5918ce35d863298fb18e435e86308b2b13bc2ca4c778baa31d62e28c71896a179a105c035041531ae27483a308f5155e0508dc88aab155c2aa84a698cf15fc2d0414d8a4214940a68308989702840654c438a6215a258ec2870b192c6e29c858c95c337a4322464d8a9e19321fec3fd055d2896298858c93c702ac27147b58af209fa06ac0a104f90346068800b01a919a628c858c8cab12fc25346538986068a326c05d0475192e10187b48a1314fc2e545078ae60ad2282c5710592026c13842c58a9e09746f8420980a20b140fa8507045a141428482090ca619a2283c1f50c96193435b86b90c86195410485070cd119e6355867893c315242d047b582920c846e9434b8696191435c86708f4f0cb41a5466981360b14138466789ca11f2332c0a70501194e6ef86428c4b002407646039c02190a1fec3fd080e138a2ffc03f02cd17f604b80fd01710d3e299856a84df011c6d6426d8ae616320dcce0f04d906de0dc81b7004909b63d386251b76319c63581f91bc2199411e834f18ee180c1368c75065e08ac32685ff0caa199c1aa8e090a1a09ba136c26d0f4e18946dd8de1069e32044f0426d84da31fc31285ad18e109b6332820f0c0618943d38dbb18ce31ac0fc823d0a9209b4196822b0c9619342fe85ff0cbe19546ec83530ca631f415687b48ca70cb4332820f0f4e18946dd834f03fa278c51480151b9909b631287a71b7609b458e46118d721842136c6650c4a1524107860304da1e9c6dd8c6718d6378411e834f18e207f432986550bfa17fc32f864d15c2312c16f80f90cd1180e3128c770f4e36ec6338603144a0cb41978c75163a194c2fe865f16352c76332820f0f4e31ac0fc81fd1bb20d4c6f98304963731dc6338a25065e31d419686650c06083c2a38c7f0a8a09b43d386251b76378411e834f18e207f416f80f90cd2312c07e8dec8cd328a4334801501da0dfc1bb85a10a420c12334c6690605289630187a718d6289404c8dec944b1994301820f18ce14243d386251b7631ac0fc8de1047a09c432986550bfa17fc32f864d0452012c0288c4b13c709b43d386251b763784332823d069e31c451282df145203e41bd80ec8c07)) (q (ReplayFast.packedGroup 6 0x13b43b788cd06f222f40d78ea10c76369c30084711cda2304222806b142139b66ce85650b22230c068889f07d60d1465a4a1189760de445e8ea11cf618f41d0867d11860f1c27383b509f611244624a0f85b203640884a0d940e3a844f24a098a9214cc2964a0781b20722502ce1b0bf527e60d781c693cf010411149518aba158c29648bf8a721ebe2b9852c8c73036c74f8418827f036c0e14137941a04dc25e863909fe22fc272813f141e159473647038b3a166c296470188860f7406d8641838618ec34583f08c731904506813703ca22fc31c87af140e02d406881db12a212f438087030b2239fc5078a111c8e17542b285330ab6117470d85fb0846279c06c8c8e8c8304dc50681db12a207943d784bd09ce13ec2248a0901b6367450283b5086222fc0d58a0f142217540d985ed06d227e20d9c5fb0b2e190420d40eb804a06cc07581d4838b06ac0e24ec9877a129a763c4711bb20fca320c6970c82071a751cea303853b162998d971d87146c2e543a98a7e0ea2760c5b50b953afe04e80ca9d7b05fc0d24ebb876e109a75cc07b02fa194a75bc5d30b753ad625281a0882b0ed420a4eb3875e14ec2074eb18baa17ea757c08303493ab624784a303453aae2b0852c9d53150c7014dc3864a370c1954ea7894a0692752c17b03493a8e24384169d4306bc0a04e9f898e070a35cc4b10d713a1e31981be826f04dc5078e87141a37ce2738db6826f04dc3d788bf1d0e281c0688df29bd30e846f48e588d5705cc06d818f0c561aaa74ec3b501b63a6c3554da59b4a11d274dc67d078d3a5e0ab8da51d2d3a6625c84fe9d2f055c23a4e9589be1042732c4af0742055473284c70d513a1e74388bf14220da41c289f89d27022c748c01502cd3a3e2fd859703921064746c6950c7d3a2e0ab8dcc9d13100c0674e87826e07aa742c40900860eba741c03f01953a0601c808a9cff1ebc5038443117e1ebc50380d10b2202d465c4e7d8036059a73dc3c91bc337842384e798d1e106a355c63d0d261aaa73bc3b7085139d60ba8343032539ce1f084e2830306140c04e71897613ea737c1730356070a732c3a11cb20fbc6ecc68d0d3d20fe1d0883e826f04dc5074a0b878637641f741379cca283422b8a0708b204dc5054d2f828e0752505c4bb140a1c0c27f84e51a5e282a733c3a11a59399609b8a0d1bce283a72ec53f075939461ef84269c13166420d4de78976140a6f2c4c7082d371625c84fa9b6314d41d64da59b92063a09bc137141d27ae27284b109f51aee0248543044510561ee84148c270c7412c833e826f184c45f81370d762834272845708b21a1c2e2836f13d51a1e25a8e1708f215843434d9b9c2e11e40b283ac8d77283435d86128d0f011c1d646139416184c3438a06907f399c72c4687917e20fc0aa84ad026e1a1c72c86990fe228340ef89510d6f06ac71046878742159450246139b36283425d856f89ce13ea0c6c5350751001e0038612826f063444f883f026e1ebc03488bf027e0bc416e8c55012215bc506418d826e22fc09f8a0f096a07cc0c684310d6d063609b81f3107e22fc09b8e09140a12bc0488da5027e139444f87af00d2283c178863905ba112450483b5078e1a1c303818d07fe31ca6d2c8bf027e283c35dc4b50d6d04de09b88bf027e283c25a8a0d0d73139427f41378d7204ec09b883f0d76281444f806f1b36164463982d713cd366e22b8a0c831b12d470b818d08f5320601c803d08f51ed602c84a68d7b0e9470b418d82a2171472e818c8d771ae422c8a0c8d7322fc09f8a0f096a283435bc4e509f506060c080248d6b10d41f784150d1e1a22359c5bd19011ac66e2856c8d5713ac728415f896e057a0fcc1f91bc91aa62328da48b73080c2dc435980360d62353c4f51b61082e297820a81ab0a7406a46a584021ed2351c1fb1bcd08a61bb8d9a838f13b40e341f783ee08a217dc1fb05f50be60fd82f885ef07ec17b422d83ee08b2115c1f7045509c60fc827084e707e4139441789d6105a23ac46508e911c62328470838713b40e141c989da072220dc4eb083510562758414883313ac20c420d83ea0832103c1f5040d001e35980068c171acc30546238d72188a322c6b90c891a36358868c8c3f1ac430f44898d6a1222328c6b50ca1180635d86008d171aec34544c98d7a1322306c6a90c1919ce35586728c2f1adc30b44c98d4a1322300c6a7099112263518488800f1804003422f83ee08ba0e2c4ed03890e8e25984e90745177e27985de9c3f13bc70f4df5840637d2326c1ff0c9914160fc85048ccb08043324df183fe37c22abc2010aad37061008dc09ba7080c6e94def863e37ba2d3c2010b4d088e0fe8222844307f411043a987320ea21d7c399075d16ee23585ba829f11b40a7421d83fa087210fc1fd043d08ee0ff823a84fb080413e450189de140227fc4ef09fd13f627784fc89f713bc27d423983fe08e211bc1ff046d08d60ff823488f7119c23d447f88ce11fa1f3c39d07cd0eae1cc83aa875b0e641d6442989e210a2281c4ef0a050ef61cd83bc850b0804142427f840209fa140c201050110ae278842a884f13c4213442d89e210b2217c4f1085d17ee27985fa8613080c184430b84060c2a183c203060d0c0e1018302860b080c1824d8f8406363a731c17f034d075627a81d48c53) (q (ReplayFast.packedGroup 6 0x18442468bad04be2c2c014804d00e602ec07083bf07d210cc22d8bba8f2f1e5c60647a181f60134038479797862da46a18ae11c15180e19788a48a0b14145ad8b03020e0b7a282c4ef09ea07b404b80b109e213bc07c813d05be02ec58983e9009a01cc1df845a8937180c24642a589e613bc56e429d89de13d40f842098c2a02e20fac04f1e8504562d68b2481ef015c2a98238800713c4279829d1e5613c427985a5050e07d414e8115061a000c01682070c8a198479a80f7054a30ca07bc2d1050e0ac415780f7013613c427782df01f204343d040f789e213d4104809d01ee03cc02e811717160ae45c74115853a07d416880031e6a0c3424d8115055d082627884f3041236fc2828b5705722d4a282c2bb057e2f1a104cbf705762da208acf4117ee2c942828287022a2da41048bdd006e1e5a3d0cf07185d1e5e02b825f011a0f5c3d08c2e822b13c427a809d0229126e14e849b054a026c5a4449b853a126a2d4c4f109ea014c07b450582522e9a24dcf41186510162b88270822b0454796429d8b5a07d60fa8405053e0a745a3448d80a20b2c7a1440583ea0c3400185a90c86377c27884f309ea1a9c172839301e610142d28ba6880b0a1c2028505164e0aac5b24405966e0aac5f941f580063cd4143830d09e213d459d840505622f940fa86431c02377c7a08c0d0a0a2d6c04e80f700ba012c5e582c71e85101659d82a51811082e02b802483eb07d424d849d093e12341058207180600cc608840504de2dca2d4c1f5050e082c103802d00661e5c1558b4316022cac2d48b4c8f2f2c845bf8c37185616a623b8f1880073cd45988f390005026e2a484f109e616a2001c4f309ea000c04d46a789e613d404dc9a50d4d000e5d884f109e613d400182e505c203cc2d28b5117860b244a0879680072ec414384f109de13d45da82b11e822f0c2b882bd000603cc5a8809b142e04147838bba80070af42b8828709e213d407c80bd142e0b7c001809b0cc62d4432780f700ba2eb47a1c54704593d0627884f30b4926964d2838c9e7f257c52d80db0f813cf62b88a169e77161c2964f399e6a2cc41528bbe9e6f029c2d349a589ae13544d24f35841e3cce27984ef13b9269617e835e928313c427a894101b62692798c8a91e5f0da44e047a1820a1e82796c05301dd1e8627787a09e5716945a44f2981360aec50bca1705bd350e01882069a0f13c427a80a700ba03da0ccc1991ae119962bc829f0cc9285e50b827099f333e4683831b1a8533e6189831119f13c9e25e81e51c3d3c9625e81e703413c8e25285fb0aa60cec11d4f218b6e0c1a77ac037022a3bd278fc5330a9215fc6cb85bd0a593c7621a843915c53c6e2b9858a9e330f4c29a803d075d368e23a8da31c7d32762558c9c9e2f09fc14280a1056d3c5601e853507a60eb2789c5790a7a0a8c2c740d38542010406946258c4a0332788c32b02920c2a787cf0f05220a6469e4f0f99560a346514f0d823204cc2144f0b8016006c0b44f09801200540b441cb839602940764f078806117a782c03b1e0714f410f49f593ea22ea089c0b502253c0622484fa9dff150410e4efd8afe09fa77dc01b02d93be601f816c9def010c77ac09d01993bce05080cc9de30114024847a9ddf145c007852902ce172c23c44c58a22168a244c63f0d2a18f427680db076a122426284169d0f3a1c31d4eed8c7602d47434eeb8962139470b8479008e059a774c009019931ae1f28024896712cc6354ee7888602d46574ee5807e010c23d4dcd80823732690c09d01e1347669083551a39039e1dd80e708513b8e01b80cc9dc30f7420c4ecf89ce3b3a313c155095a06ac3134d3982ee0ed469c4edf82ea05cc4474edd897211642814edb82ea395a767c4570a0127fe0ab89fe9d8f0f9c2714d3981be329e76781c2993b0e84763462782ee189c0a04c9b99360a4c1468299194d326e64d8c9d052234e264dc289052e326a6b8c145030d32ce65982911ae13b46022854104450f560238e0287970f541e584a69ccb15342a584a69c2310fc6f44dd587e2376423a4dcd8a7a0ab41114d9389ea13cc1c84c85874239620cac2a50329286e17082b6942f3754330416f990a311c0838cc482d705bc006816a93ff05d46e647018a9e08ea238c471026e1c0450f837913e70da44ff4701826e11c4768870113e60df442049f3826e11c4768870103c227ca509c4bb1c4518de0b981ab095a05546d284750d321a843f886371c22070a4f9c1370d360df44a947018e0221041bc87b186d220f2380c1e103d212b40aa870113e6254a380c4ad02aa05cc6c987b10e023674509806b1b491c063d88173035616440688a17016a110c7328701143632e26c9c4bb1dba364c256815513e70de44f984749b2705cc0d584ad02aa3b6c2c88d9301a2286438084431cca287465c844d14293b763d98379141b0da43d649f38d321fc41b4894f13e61eb40b98a0c9db7139c6ce84fb142a10c4224806b143a1aae1da86aa9db301040654ed7814e009276ac2d902213b4e2b284629bfb15e46fe4ed188e204dc768837914413b461b48a009d9f3a3420d4dcd86863732766c4cd09f53b2e1ce84e29d3f15042e44e7f81be070a736c06d02212846247842688e304dc46488c703c207a423888bb06fa2332238c1371196201425684651112) (ReplayFast.packedGroup 6 0x3b427a7c51d0a4e178c6154b978a4e148c1ce8b969e9b39942b34b8b8a3a0e6c291839d17153d2e02980ec9e930b841ca4ea980923aa27a3c57905093d1628885190ad13d0602282209e73369c23a4f119e220c9a79ac14906113cce11a823700c215526a8cd8305263542796c4b10cce397459b4f2b815a0a12791c1fd04020aba783c9511b2d35de1898d769b2f09a42a78d969e07083c50d4db1879e36c2780c0d905b2043a2bbc53b0aee162a770c5790b153b5629885671da314642c54ec18a2214842e54eb58b6a17cc2888ec09d5f014c0444eab8a2214842e44e978a820a9c4a04e03866a0c2a29fc53f0086380a6f0ce191bc139de0b9813e9cbf16dc6df4e198a2614842c54e118142033a6f4c5410441378629c85c881cb0edc0724dbf8a82172a6c9c42b085e0edc2314d0783fa0c9266ec0d9038d31ae2cc8ee09887002400580ec882f0f7406d81c31d1a105a61bcd41051a35ba619ccd3051a3372617c20f04d130ae1cd8469094d030e05e80c30049189e62185310c4d309e2488eb49847080c0ff833e983f125c2358309067d30561ec8c118a6a380a375c4650c011ba637486eb00490f0e6f083c2981b05fc7574c0986560c942db830a9807113c73b449388a213f42478493085213840ea4c01895a3a5a5fec4ab1c212fde2558de8907f12ac41f458f8af2163a503c177140d2ed62798bb4966314fc5984bf389ce3c025f5c0611e45066602a819881a702840694be58976391a06ac20101a92f8614f86a4966f12c459b4bdd86463b425ecc3011c312f462a885a2979705fc792442d885a10ac1dd8c6a978f079c35c46b587ba1ad25e1c32b064a16dc2e44bbf836a07525ddc06b1da92ee60eb817b034a0f1471a4bb588d20e6c26185d5094d2ec61cc839d1cbd2eb625884e51c2d2e3e1ce8523073614742288b8e974f0e641ce84e708ae10225d1c4e709fd2e5e2f984e297270a141574b8f8b42109a5c5c5a1085d0986130821e970f166438a4b7f85ca0e525bcc35b09c52dce2208c9c96d33c5c1584b538bc22d4a5b2c263033d2d8613189a496b712d423d4b57898611a41cd85d916a705fc2534b5182f638525a6c7570a59163e14f858e8eaf1d5c3a283790e5a0da43774b498986391a5a3c37906fa0c2a5a1c73907421d025a0c7510e9a0e843aa43e5841e0c9a072c0e507ca10a22bacf1b0b1615d42fd4b3b876a12bc0aa883e966f139423d4b3188ee0eba595cd71028a00240b34b278ab63aaa592c0a7164315fc1404b1981be071a1d8c0430a760ec212ac54f04aa14dc10f800904712b8613e827f00162b820cac0a103292c4e101820106bd2c2e2c2852c96130bf41c74b0380823c0a570c511043d290609781f0942f028413e49a58a6e2506020821e8f2f09a444f46a7824603ca33dc53704ca00ec10f466b84be0b22331c6490c1a01c2313c5190b1d13561eb808c854b0d14313429d92fe0e844bc424d863a0d7a09ac67d1ca504562a982368137185433d4003800613c427a809b026a04545ad80f3053a2f2c6008249054904560018135022a0932246c05d04690456001809b026a0a7426b84d5093a13cc24f84f5091a198c18f833f0229198e613824517c10a7611e829d04122d6a152cb13023a2e4a14ec23d053a153c11c805716c20944581429d847a08262a78df0826b026c001823d09e213cc27a85a5026a0a9417280f316d22d94154829f16a22d5c1638b53072608245b0413589e613bc53140e19482036c3db409b81c2026c353848d0d4e000c126829f09ea13cc1c7838d05fa04d424f849d067e08f45df8209849e1e5a09ac003053a12341268135053e2c841278bbe813713d427980e1071e0e3417e8353065a1a9c143830d182a026c1928b7905420a6c3518b41180219ac04b80fd005e06f4104409b8006198c04d824c8cc70a7c60f424d928209346008241049e198a4a0c23d134a2ed2070c003047a03844a0824d134b2ee41228251175a16a4585424d847a08fc125824d17a216a458c494181c226944a08bb507262e1a4d2cc0107262e5a4a0c003047a0904127866307262e2c3cbc5a91611198e11e8bcb0b522c4a30bc057047116be2a782368593015c11a411586be0e42070c48d1e820c342d782a9055a03846088be5181a2cec18f832305922ff45b9835503f10386246830d022a308c5a080e117d6309c16181f9063e0d5460a4115800608f41228251022a16a42d68bdc8b5f123400184d709aa127424f8c37063e0d7c6c9833f183e16bc60483931745123600182a3053612345ec8c09183e16be11e8251164216a602b85058a9e08e2246cc09048a307a070cb7901370c8c61340039e660a9400180b1050e0c341078a1b05c20abc04d85a901c22da42d68b5a81c303846a186490c1a185401884f109de025c282848d01fa0afc16180bb17ba0fa42d78c2f04be116c59283bf009a01ca246c09701c2350c324860d0c2a190c7008031016213c427784f5181a12345e5825f162603ec0268073017601c41df83e903122e4c0f6845b0279182e06e89888a0b03846a186450cc2192430686150c86380401887971c1612345e5825f1c162c4c07d804d00e206242828b9281c32ed45e18b51058603822d4cd07014e16a413440e197862ed427884ef012e382c07e86630cbe1984327860b0c2e)))) (q (q (ReplayFast.packedGroup 6 0x64e0ba81929ef306bc7bc501197e62872316c06b0c59403e7d780f2a01b10046d84ecd81163aee00980ca82bb057464b4261851a347a0d3c03b04c1068629085ce82bb0a4468f40eb850e0342040c083034d01ee0bd8081010e06940d0845d00f605740754415897211347668eba878f105464241c9888a283c06c86190c3a1fc433e83c703910d3e1a785e6a0170ed421d841a8d2f136c758465d8cba1a5a72ccbff17f60cbc5e4468f82aa396220ac6990d1e1052804c1e91b6d366e27284b10b8a2eb429a8d9aa00f131c6ea4da382aa12b46d1447d8b8a11f2802c0370116400e00980cca003139c224840a9fff05540df40e38986038a7fbc1e5093538d61eb819c8c633fdc72641d78a6639942b541b182f6075c1e281b11c6915f67e6863087cf15f41f34f5d897e175472385c30b7e3e747ae4fab83ba0e526d4c5411f550f3625383cd0349021e0438da89ffb0b547d84ffb85ae16641674ff982f2057470a4ff7984e3a9c0a8806717ed3fd604f80cc992b1fac16c8a4698ab325407d8c549fe72d0c39a4b5389e62d4a3dac17d0f6919a6287866896373aac58d4bd1894e15ec5e84ff182fe05ec1c44e2582f238924f4c5d918e918b625781550c5a063a4f2c9e513d1303625e81e518193fbe1c18fed9c863bf42fd46558ad615a42ec86549a5f3fb451d837914c52ee60bd81a51772047c6974fed86d223726ccc069095a36640494feb801a0c2a7f4c2630d053f9e131856a9b1f05246c7837506113dbe2208e7b874239ea6ebc533169118e621e86388ff7130c2ea817b09ea076c71d84cb099e13442538eb11bae07523f4c1db09351a9e0e886a68fbb139c7b7477f8fd21dfc1bc87fa8eff1f741b4877e9797130c0bf85d909de284c0f38bcb1f9e126c731864b09960f2c2998e65067e097c2b54fe59ce614b27f1c06304713f8628d85ce9fbf05f403e8da89fbb126424581a2819313946408f2c818303040648024961711a423584d909b62c2a67accf5062e34aa7edc535075d126e25e8502841b126c1064d478026002c0464d09854619ea67eccfd06360c446844cfd99fa0c4c6a34fd98026002c0444fd7802608e277bc24104193bd677b8ef507b13f560ef8edc9b8b11646e24fd383ca38ea715c4af1c553f460bd81a5177206c609081b103a93d8e06d86391ec53f3e0f38e3a9f9b1a3c3f881ab1d4503a622880e882b7050c0ad4fcb8642363a7e4c015003603c27e0c1771f813f1e0a381ba8c0306bc7d983dd0c013f160fe81ff04d13f0e2d185fa9f8306ac7aa4fbf835e3d527dec03b1f7714dc1104fb9814e09f27dbc46d08ce05b27dac5b706093ece0d78f7c9f570c8c7a04ca3801603c2241cfab19450f1e2418487078d2e765cd8b9d09c53ec611382ce9f5f109c21583bb01d9172e2e78b5b0b9502e601781bd01713eb604b80ba845b014415f822c811f015c12b808e9f570a4c14c8cb09947350414b8ca29f5315547644e438b0209fa20cc3dd086e037420c8e4f1c853e9e0a381669777119c23585ce892711145dd40e981d2124c0ef84cd09a210a425181d48c830f7421b80db016a06ac3204fa58bda17ea7d1c3570b4d3e86261817f1cc636ec2ec8e230c96099c2d4833e81c7038c0d88bb88b07160c1404e9f9d3e0ca24f2c8b9026e0de41b489e49f3f03446f64f9d8abe156470d46398d1e1fc431c4c6b802e007407646bd8b821af2308c6110c7d1af625a86bc8aef10d4635449383be124a1fdc3fb0aed32162558c849e57160c7954eef80423bba78fc2011e3d122621d84889cf712ac73d4da5895a369259dc43516753e6e18f8f998b6e173a52cc0db01b229627cbc5ed1d613e5612e82ee99bf14e42e74c8d991a041c66f4f938f4601ac4e949cb9342037c4e5419380d2064a23ec4b508f9064e1a281929bcb006400f839b01da10a2227c68f0fe2036c0e481c7090e3792072c44f01c938460208e109d9711a47654e9f9d3e0c92683c2031a0d3e46236846b06150e9e1d3847a8c73036c31c848708353e3e06c8bba99bb06bc66e444787be111c75d4e278a5a17c47134ea387ba036c7514e25893205f47124ea789223a9a7c6c15508e93e2e007802102cd0fae1f586ea9f1301140b64b31808e2cc27c3c3a111ed3e1630982689cbb11ec72e84789f07091c0fa4a0b87ba282a29dc53b0a72385a198c1770282089c198462d8c5a394a7c0c03f02d1329e21c83b501be329a7bfc20f05c60ada7bec17703853dee292858c994f16646534e09876a38227bcc1731b32070a694c5911a513dde02980249d673acc2054081810205840ce4f758fea04427afcf5f038d09d613a835e9ee7201410788029ee33b940664415886610527b7c44909f90e961d28bac88431084253450988f6142423c46218c421a827b6c61f021d38461508e109eb712e47ad4f6b8b060f9a505c3b514153da616c88469ecf125c2fd46678962199a7b2c4b9076e11341ec4f638c32043a7b0c4b11dca3cb2308c0d90c3e2eea304c6110c113d7e3fa810e9ebb1c0c2fd441789da105a242c5e10bf5105e1ee80db086e105c0e184850c03180431d40e788a2039a7adc44d09f53d66298856697870cac29c8bc296132c241af4f57886a037c6354f55886a037c0e18e8d18d53d4e0208de89d87143c7614f518a2a149c2e54ed18a1e) (q (ReplayFast.packedGroup 6 0x1afc31d8e208d7f1bac3d98740882f05cc20b441b835e07041a984f50d7e036c372883b0d9e05cc21e813f0c7e1a5430f8d9d083520ee27384bb09de11a4011801f03762e5c402c5d506fa406a35fc6bf0dcb0da437246bf8976139c35f88050d8d1afe2738db703d20da435f441b8e6a0ed4035841b0b5a0442402c45709f51ece1cc801100462cdc80e8bac8e7b17643d946e7896a171423f44f58dce1cf225bc383070a406a23ec5c508f906d627a81b51d9511f625b847c8f6713bc25d8c2a8ea709947de47298a4e14542e78b4884c3098468a46e78ea61ca41b486e68ea70de43a941838bb213d40c18c2a8e2714ac28a85230a3a2d32388c1ab1dda0712385cad30b322922383cef11f7519fe0b9867e8d6b0ed41d086b4899315047cd419f872a04740e88f4a81030dfc04081e114c50206040837f14c50206385808109ce18a46db8a4e81031c2c383808106fe1f040cf8a5114ca29542328de70886238422681ad016a296c1f8c4eb07ba13241f8470b81020dfc38587c1088a29946db88e109ce2954387c0b519391c3622485008e171ae41bf8a608e0f0ddc1bf8a3e8bc7363415743c581fa30ea164c09d1dd234820eec16d0012328a0d8c1b1105201ac4d141b180d201b4424408186fe298c074808103ba0dfc4708ecf14b6067c0d88b3b14a906c676e8a50833f29947078a6081030dfc040884e82bf0d0c0a98cf281c7392c0cf408186fe298c1e2808102f60dec1bf84f5097a3d3c0d8408186fe1c4c040837f0e2a038a040c15f08de05ec0ee837706f60dfc1e285e30102130c70a87b3034a37d403f82c90e0e1c347e88bb90e1e1c2c4ce470f8e1e1c2c4cd470f9b0a26a2386c02302d91c1e0bd81a5059201fc383899f1fa22ee4385cfbb1441178e1bf8a64878b0dfc389415f83ba057c1e286b91dba292a1e2c15f03ba05ec71b8a4c82bf07740bd83c50bc61c3c388815f14b9178e1df84f506fe0dec0ee817b097a1c3407481a500ee06c428f85290e160ef46dc8e0f0bc51c363868e0f1e9d06c60ee817b097a06940d88ff68f670dfc53184310fd11c0638082688f6308ec6e3408182f60202308c611140d1ea6005822288fb058c23f413782c611f2068c0d1026d15f60d5857d1c7d04de51187a9026d1a261ee84371f9a02d41f8c68907e11eb60b980d92042070a3d5c2e70ad91ea6068837914060da4465478989ce3f3a3b7c4511fed1aae7d3800b1f8d19fe257806b1d3918c625e8bf281a3034409b462183a203ca219cdff1f510f0e25583a108660ed41e143a982aa01ac642862102250346464863101a2079c7e78bc709ce19fc50f8a19119a23242c886ab0f663b7450a83a91ccd1aae07c8f9e8cff23240f38de708623f3c27384cf06f20dfc1be8eb10b2e2794346867f0ede222445e88bb01b20b6480a467f86f219fc355836913f91aae2638a0c8d1b079c7e784cf0bbe375c3c444c78356036480f40d18c62232425d80d11bce13fc26784e7098e0de41bf837d1d62152429989e50d1a1ec4402468d91921ae43468889117a230c76f88c7035e3d54462844d08a223043b7806b1edd1a3646486b913e623242568f8d0d321fc434686ab0f133b7480c856a8d571e246ca87aa8d1b18dc33fc369129d131e46484bb01a213fc2738de708621ae446688411432287c2568f8d0d3e1a3433f87b31b4602d426383f08cff232476e8bfd1429034631884710b8a1aac06888cd06de27c2068c4710b8a16f42e088c913d6139423381e109de20f4068800f1f163cb2068c8c908e2171427781e108ce13944f585c10b7a20f44a6843103d21ea41bc883b0f5a19fc4f2806b01a20df438183931d6217ac70d8b270a9e227c77f809105aa317c620834513e92536011801102ce3cb241ec5d507960f3c2e5837d16551eb61bc87ac8d57232423889eb086218c42e281e103d212ec6ce8bf30d560de441d87a90cfe1eb64f6836313f519fe257806b0cfe222446281731d391ea61bc87a906c61eb241dc37910760d8c41e467f8cfe0dbc4f7467f895e394c33f844f129a0d844a746ab919a21043d9895313e2285450e84af00d6054c3554631919212ec5f28a13119a27dc5fb8565142a18c44208175095e2ff40f481e108e21ecc4a984e50d0e11140358e9d20212ff646484bb1bce1ae427f8a1f09ce055450c8bfd167601ac50e84510f6518c64648be517ee159450a81e71f9e2f1c6f384e7143e10c43188a1897ef23245f284bb0bce175c50989f71c82227c6a48a1f1a52079c7e78f251bce069427381510862019c1eb8a1917ee2852694c8c9097621041a2847109fe139c6944d4993d62eb429a83cf0ad534fe2ec84a69a6b192c19f4d3384be16a2632c5b71f950c4611383411a660c446ae4a21944235ec6b0823f1a9128865108d3f048a34d2510c24104963562464c8c91441317e6378c65047e317a5b2cb65064d315e62b82c91a3138b67168d249d2700e474950218fea124a4ccc9990321121e7aa8435090e06ca80fc2d9016a3d7a80ec5c502cd406e00c8023030e30aa727c06b076a037421d81111c9e106a80cc2e70729405e0f18394a02b3ecc31f86af0b6128062558474919304dc1bc8a0106d22322809c32d044e0d0417a86971ab9361617a83411b09355622a840e8d2f13cc08a86971e65354e6a983551aa9) (ReplayFast.packedGroup 6 0xca190c46708da00e4190816c8eab089426e84db08ce11b424b849905e60cbc19f835f0eaa2dbc01c816903362e323aac46d02a206f460488e2875700cc01e8bed006a1924306861504820894587804f071601cc5c68b0f07822fbc1c580b1006a08142338299075604ec02f877f16aa0e847d643ab855e1e5a03ac4d908ce132c03a4043856a034201ec6490c1a010c59a803d08ce0eac78c8b0e875700c4120846708da013c1c5831900e22dbc0c48168871703ec1c5403d848200f40238b0f16de013c0c583190eaa0e2e0838b55171a017c5f140759d660eaa021c6490c1a090423380431e323f6c58783bf005a013c03a838b1183062445dc5f916dd2226021900c806700cc12084670a5e2fb45f883b1166a350c14385910e620ffc5fa85ab17dd00ce77b8027804e00b40198b0f16de1f263588b8c8e2f00dc234846d013a3dda358c46708da1a9e0cd81688cc7125c24c820303fe341c6118be7178a0cbc38b4641851a2fc22fcc46708da3e02283cb7103162c4218cc243005a0c640c586631ded131e65882911add0a5614a8bbc890b143c28885a088e7006400f80ec883f12ac719438d894217e4213435d8886131a0e5c8ed0c822a0c51687c9098e2592054c015003603b2052c5a118ce141a02fc39302460bbc131826705da1a9c0e881eb03e212f402f81a30932016c0e580ed013a029c05482b50a62222445d405f871a0e4c09181d103d607c425e82ef04c6099c1768c430d4e017c04e80a7014a02a415a8531111222ec26d847316123eda02fc393024607440f58197071a07c425e82c50d4e12140b1805f092e11cc714838e80bf074409180ed00be0e341c981eb03e212f4177826705da310c35384f1094e39941ae841f099a13dc2738db3084e30542fc8c670d61107e1ae82ed1886107a242c0ed00be00541768c4309e205b47db8db909ca39941ae841f89f613c420f8449089a096c06686b088e7136c24b84cb0726048c0e881eb03e212f446085fa871b0e4c09181d103d607c425e82ef04c6099c17682c50d4e0e241c68ff11cd2178419f864b17ca11cc26584db090a230671c84fa88e717842788b5308e6399402f8f5901da027405382b4917707ac0f884bd17e607c40f584f11bf2133c27b84e5084e3ebc2508ead0016006c2ba816d16120e32444c5311c72201427d4849871212141c646318c6207aa402c4e71e3507d62b882c703e90d762ec85d5071d07d60fa8deb04e1096e1ae8b78805300a4084807281ef096c07b47a1829205a2059c2db01651d5601487a08d1f12b434740c9896203223a2c5e11fdd1bde23686f68e7b0a8c6fe47318ae62892397c4ad1f19023e01d808e8de70e743794727971603c2392cb8f01e11c8e1538b608e2b0ab458140ad815a3daa2c1c0ad0b051af627486bc8dfb2ec407846fb964e3c1a37bc499183d1bce6f280f08dd713947b046d189061b2615b80d08717062c03a4081871602041c846419506110c3e443a789d20e9a230c45d174611820d0c511034113d627a8d6b0586335a27ac2c1057e33b2275cd5b1b020b2c670447f841e15aa23dc20f1b85106e27384e2816702cc08741b59c2e0c8c23d41678732004401181671ea211fa078c1b501e213ac20d86f706f21bf2275c0f10df606d627584f5036a1d2a27ac4eb0e5e0de43ab84f502e205dc39e872489eb13ac39783790eae1bcc27a864120123f3c36486d10f6618dc3aa46418732148c28a84e509ce1d442c586410d9207a476e8b411a5918b60f48edc89d7106c39887570e5e106c39380f1100a3f3c26784ea8b3f12b431d8da71f1906d639785230a3a17542d18fa4830706ac0e340f18b3e1cbc3ab80f106fe1b2407885150a4607846db84e70b16004400f80cd06fe22246f686f281e3106c393818310921b3c36380110046007c00c86e30f661d040b4815501e21c520c1c6c709ea10f425d81830e46106c39380110046007c0ed86cf0f6605a437181750e8205543168d9d019a1ce405a8c9309ee06d42f6874a8c5b1b3c31686c68b3f1cbc20d859f0e5a0ddc3a2459f8836167c3a583850e4d167e0ef85150a4612ec70f858b09ea0e6428e837f0b3e3b743758b871b1122263a8837f0e7121260bd801f003203c45df471589ea32fc1c280dd0e2921063ab883b87320e74291851508ae2e9c273883b08151d660b981ab1cfd1cbe3a3841b0e5e0de43ac46f183d21ae220dc41b06d21bc241ec1e91d9d20ee063858c8e9b05cc6cc46eb83be3b3c35c8b408dd32cdc5ee8bac8dcb06bc65346d380d6159439a46cb835e39da361cce319ca0cbc66c46bf9e1e0342348c083010a15aa20dc41b0ead13ae2ea85230a3a3f0a20dc6bf08363f3c27386e50976106c0f3849b1f9e134436584ef16ae13d427583dd0dd21a4434686f3035a1bac31d86fd1d421c92348c4f5083612ec0f3849b1f9e134436586e9086213bc5ab86d3035e0f7427586eb0d2218ec0d78ea11d461b0a374cbc70022008c00f801906d21ba2365c01f003205ec75281d5024203c220dc41b0d961b4e1b486d28d971afc1bf83690de51afe1b486e28c5b18b439a441b89ea106c35f874d06d21b2a3a6c74d10760704402483b835e105c364474d8f6607040f48edd100a1d343684805897613bc402474d8de61d5459d874c8d7f13ac0d783dd0d9e))) (q (ReplayFast.packedGroup 6 0x6f45be409b915a083c4614097804e013639e8000800f009c000804d012e0174003823f048a2eda04bc007048a3072026c007048a30741438007048e08fc122823d176e3c1458b4007852e001c5eb804d004e000402ec2a301a101360038bab04962f3a003c0270002001c2a7802f009a092c60e404d8a9e2ef4017c20108d611a402e4007804e00042a7815b013608f410080071fae2c7c234846d0076082a003c15b047a094461281bd052e00bc058831f182607ec0a1820903f22d7c60d8097009a17f41cb800683f3136423384cb1d5231641e7840e82b7080423584690af214f4296409b804e0004100846b08d2153c5be805d8af23832025c04b004e0004100829705a202c401686c88097009c000857f040211ac23485490a6e14b2021c1bd06e500d62358469141100c6018802f16d900ce1f68c28804f009c145826b05a202c412e8d07005900ae007802c804f026c01385ad1831009e021831f184a0174021815b041e009c5c08bdb037a0ae412288a0804f0174021831f17be0a2c02182bd0132009c32b864f02b60864107826b061a11ac2368547048a00cc11580351e860cb407c810b00960c2c1a981f9005613545bd4043851609ac16880b1008501762a784dd013609ac18684db046e097c1a9835f05fa07e415e82bb047601745b3425f88d611b412f82bd1c06306212fc1bd0516026413582d10162097c60c80270cb2185405c8107162a22e411782ae84bf11ac2368e02846f026c145809908d611b45ba8b81057a009c6ef865f1c06026c5ba828b05fa08ec11b805d047a382c5a7409b84d6137426d82f306aa0d7c04d825f057f16b45c0425f816209ac1798d0706520a2c168854904aa097615980d081370a2c04c826b05a202c418681bd117a0abc10788a703f20b5405c809b06e509562358469117d08be12b8616844b136c7b3421b84360342106c21901a1056e14580d0806b0af479e402b8002137426d8b23160a0af418e835f162a0d544cf4027857a1012000c027175e00d41128027175e00d4000831f17f100065b7820d00022fa40138baf031609945874001841a08f412a8b6f17ce050c5f48035061a00ac5e2832f069219bc3388e010c5e188c17d815b0a160004117402b841a08f412a8be716de2fa401a830d004e2ebc12b8b0f0056056c302867506a108360138baf04ba083212ac20d004e2ebc12a825d8e2a2fc212ac027175e00d41078b6f17ce2fa4068836504aa0cbc12c8bc484ab00d411e8be9061a378c351420d841a00f45f18be904aa09146998bc484ab08345f48255166a00d40138baf092e126412f8b6f037a2fe418f825d17cd097e0138baf041a00ec3e4425d9a662f1419f860284ab08340138265175d08b610780d0841b00d40138baf041a08961918bf8841b2c3c01e8be317d2094459a8297006a009c5d7849909162dbc0d181bd040b062c7b941ff80660b041238e0683ef091419789ba823b0474757405784a23cc2028c46708da3e2201ec027175e014401e8b0f004e2ebc24c848b17f22f745b781f71d2e2cd40de8be90346062c02b880283ef009c1318bae80e3011429b821e80af092412a8bc4807b009c5d7803d00a30aa45f8403d804e19ec5d7403385823e0a016c54903ed009e5f4820500662f140ff803d005a2f8c149824b0a9e009c32386450ce6198402b82df00e22d541618bf500a207de23584690a621eba038c54f08ce19346f8832d04be0d24587818903162dbc5c685f9055e11c202bcbe300ae2d5402e807080af03e407e8101020a2cd45878bef006e015c12f84d480e3153c11c823b04be0cb45878349020e06240c588bb1669009e0168be304960a4c01e8027040d014615880d080870abc068402d80662f140ff846b08d201445fa8553005a15cc296853917f100b60198bc500a22fd407b8b0f049e00b401e82050c82081c32386730086097403885ae80e715cc2d14071865a0d240c4818b117501462cb8033178a136424a8051058a10ba028c05100662f142d4859709b6125c2fd8b0f049e276c2cc89a880a300cc12e8bc4807b0c3401acbf90a662eea019c3150482119c01986490c1a00d42978bed17e22fe41d88f19166a2c3c018804f071601cc03883bf03162cc45b7403580a200d402f8b8c806b090401986490c1a00f45f6803506422cd40fb832f17ce080c0288717161e013c15f809d044a08145f1826905260d2c44f8b8d05620744201862480a30c8459a8051041a04a45c6420d971a0c8459a8051006e0904019803d17da00d45aa820d17ea07dc1978be708d60cb423683070406190c700820508d2119c358832b06322f8c11685451b8626542b98bf086330c843318b3480a300cc01e8bed006a2d540288321166a19243068b0f07560c640808b8d17c6198e1c982ed05562fc218cc2410632230403843ab8482119c23680f9063201c45b781891f010d2e5878bed092a122c5f783d9078204343cf42bf81f2046c03983c117dd07de5c68321166a00cc32386730c8638041208349031217e45b7866303162c3c094871716aa01440fb82bf17c60e4c13382ee864300cc323867304821e9c5c683ab040a0c84236846b0eaa2f9c183832b0072119c3534321840a00cc1d5864705321d545f3867908d611b4190834b16de0cb40de830b06a60dca1a5c2410696) (q (ReplayFast.packedGroup 6 0x10664928ac515de0de41b48aae880b111406c8f8f07e71fd473743d1856e0abc29d8ee0867b02b412d433b86760cf421943c1966e0efe20089ea857301047dd41578572055c40743ab94d20da4473439789a20d7a1c5c39b073a109c078437381a20d4e1a98d41051234f21a9c293186d0ca619480d08043003c01081691a0d0d460d5817313323ffa1a5ccb3052e0a24656434986960d24681434b9aee0d2618b830f1a010ca62638289052e32aa190c43f07420fca18dc27f04fa14443d443198ae62782189c01b001a032a182c00b1df50c0e7d384e2860315044f342fb85a204340808c8c85eb27ac27284b108ce13bc640808b08a63d6c1e882f3166d052e00a814b1d910bce14a8fa71d8d0b1629b8568844312ac0368e5a807b01a41a28c56806300c4110837905c20772018c2f304420de41be837f05c200c417a803d05c208841bf837d06f20bcc01882f505ca0da41be837f1142036416284cf09ce22d46f385d5040a3ac42ba8e3919950bd635c899f137225144e2882f140e167c453403184423f3c27382f306f20dfc1708031133e2514453835d138500c6110837f05c200c401ec369110d00c6170803d04420bcc17283691f9e139c26788a10dae1b5445a80d917ca17541028eb10b7e15d40188cca85e708841bc82e505c21e6c1b4876c844308841ba82e105e90b167e78e990a0236dc2188949106e274c30889bc84430b1411082e505c21e94179837705eb27241b488b685e726fc4a580d9140e18fc30f82f313b2367427389d51f9e124c41c42f386ba22da163c06b128d0b1617089dc84430b844d4415f8b321062093c15f024e0c0467a800d1e41049e0af8d8f18ca144c7a08220807b0b8401e8379136e0dbc45b403d824e0b9417082d1007a1e644cd89ad1286337406c863f0cb626dc1be89ab058e0bcc62180a9058a07740b6c6b902d90b1666e863f0c3e0b145078067033a228c415835d1f1e26cc4d88d9d13690b16222844313620b144da42f3998e33241aa832f05990b1e3cc899b128626dc1be80d906063ed40548ccc807b057c01e82210c960b1a01ec03d02bf057c1878319062a34446d48d2682bf3494716831319e636a4695412785c20ddc1bd82f3024e0c1417d86b902d60c640af89b906c222920afc2f502bd0c66692831719e1057e417815f114d0c166fa8fb519e9049e1bf82e505c2049c4ee430199ea37a416342fb938e0d84459412782f61ae424d8fcf097a134479281d5034a049c01c8053089a0232179c37f05c226da163c2c71a260c6c67942c7862a0c5c67742219a560c5468b403d844233d46e9800d007908860228f350a260882162c62913650a3e2658f3280ff078c03f819c84e30c042dd41dd938e0da445941279f92077208cc4bb17e502ee0b587a1064d01d62528491027604e40d2404f83b62d4201ec31f1bd100c6381837f01e500a625382fb060a048c253811f051e00a402381a508ce0bca014c12702321364265840f005200ae15482631ba100a61628123023e2c1c01881230996046409384d9081e1994000809907d203e4138802b00ea0efc5c4804f0246049c07c8b9b170a00f412180bb0c1200a2138c3e9007a2e2401880990176183c6ef827117490a3e1828123094e049c08c811f08ce3aa4163800f051e2c1c5c28b9f0cca0004162802d01322e245d2824303e90a3e2338ea9007b2e14147803d0cca2e7a163c467182a01d2138c571058e09c2182c123024e129c5cd84a705f6046409384d90996102c08f83d9024613f45838b9907820fb457142fb8232048c59642f388da05a216fc5371fcd074e253805b03a50b0625f83d8857f122409f42bd80123a4204bcda9012d0ae60ac815310e10a560058e7c85170a2c1b482950bda29a415c837f12c10ae615c85ed052a29a414584cf057a12ec80487c30bda133c7e7885109f60afc536835d144d0afe218845317e629ac33f8a6e857b17b414a8a70857317b4539829586de0a2e2f682b912120a2c2f685e9052a0c1415e82b90bd624ec26186ef0dda23f446e8b27202622ca14ac37d05290af615c88ea85170a2c40982b9852a0a2c2f684cf1f9e20241b1880c852b0ae4473428b85160a5415cc5ed06c6240a145c29505160d8c15c42bb835e1eb215cc5ed1212234c15c837d11e10ae626784bb09f610c42f6837f112205cc80487770686281c31e863f0c56187c71589050aca283c03488a6852b23ac2f688e511ce0dfc44681af099e0a2c80487730db61b647ce88e90f5a233a145c8ed0bda097e1b1890a82af055c48a424b8a66388a11fc5331c8108de29a85331c2d08ae1cc8bb5032e2d6a103c00d011908162998be483f712c428440fd8aa20ef205ccdc503d5025e6fd85410b950256157804b99360342021c44907be3a1470940338986388a013c0331859001e04b81fb05a202c4364804b057e0c340038097006207ec10282070c8e19e401383530085009e18680270002001c0fd80970062081410385790c9218546e08285012a08ac07e80b88457012c2d68b66840b025c02585ad178107ee04b802700020a1c14a809b8a62373a04bc0b1012e07e4003829701362df401981bd1852081413281fa840b2c7c7ee82051839026e0038097052e02c426584d903f2104404d41fb88ce22c41d08c2d07ae22aa04dc09b0287) (ReplayFast.packedGroup 6 0x3a221c6c427071a0ee4502487f87ae36f22d9c53700c301842d745538b6636fa031c2a1142d01862a7850500c60182009c5530026319a431c0091d7504a60948ee290a302841508ed88157138c12d80ab0b4d20ae1538ed88dcb152437242ed850e0bb2080c1011e51208e01d8de8902317541bc82e51fd915462c185a518ce2c942a84805899e3a523e4c15710a519561af838880c3018432a40138aa6045411c80130706169a3dac5371b9503561bc80d48aa3154421447af872609823d4c5fb1f4a390a285cf970a151afe15a86be8d5715fc2a485a28b7b205c035892281cb15fc60280e505090cf62de8c70815b02b419e86aa8f4f15fc4f047a191aa22a416a87788f3f13cc134870117d637fa13fc28704fd1e6e0c0833e8f33222c35d87708f2f18542478bf280b703bc02d8e0482f7076c0bd47559222243c48983c301050ca61598328811b023404884c30f69016e02d80ee8243014c090426587ae099238bc53d0552069a090c121011909962a482651cd51bee3c682d912ad1b962118c0485e30a1c17846db81ba244a2bac8d505b21de20eac4b90ae905ee0bd81d48daf3c74572843f15d91b5657b859914c50b1e163882300da2062163c069058d038636a80e101b2037c3f346d58f1a25f406e89568d931aec3be80df0ee11aee06c80db11b11ace470859912651ac649583a112451aae4f18284829b053427146779e5619da2f9c5810be50a7614e897a8d4f12f40bd8e60806f00dc76646a3850e19d425884e513d61ae422b8131027614ee143853a8d2729e41d08a768a77120c64d853b1bb919e623386788d1b0b5c7d8467f9b4e0e7c34741d583aa38c2064ce93019117be035806d107115f625884e51dca033414a86ea886f10dc2be442d871610b2138c5ef04e1130618f8e5e81070fcc48a407b810601ea1e6c4c10799067e053819e893f127c71244b789e612da1e2c43b0cfd05be0b78c5502020f12342c4e509620adc15880a11ee119e66c88f708ceb1aec37445c794b2257406e8986874b171c1d24673846e159a0b2c165074d0b8e17180d08ce31aac3594231830a08c419f46658a622012331c163026e11f478a819c8cc31714720813702c611f478a86528cbf119c35e84e90be23f9232cc5d71c3a17c4739465788ce14ec6fc464f885203c2326c587172519266fb858c875311041d4408381063a92323c16104320c92322c4ab1559190e54e89dd044e298a320c2270c4b2ffc7998d5680ef05f403b81a48087139c0214113888612ac03683a1022639541e44623841e185e34283248c2b112472845558aaa3f8a09ac1350c39184627382b50822103c2298c588c1f3d543fc43b58b123cea0d9c0df076a10e40d940c5887203120c8c1911b921a3a304c0371a8e033215cc2b105720aca2fec01502f23b222ddc2b11ea60aca1b9c2b106e5131e28d84c68b53386c75845478e0603ca0eac4d103a9103609c840c898f14842d1445788ae15ba243c0df090d122605a8f6c817302e474c4417855e09dc37d415f85b2057a202cf571d1a1d621f9c41707e616a444b43f3882e12242638417120e151c3bf85bb11f624e4202841908860fcc20b88db01b20b647d9863f0d5e16c42cb89351d62079c2678db68b77105c1f98bcb1269151e20b84c712720fcc20b868d1269131e49b841787e6151c2fe84170b76131c6f3854706f20ddc20286090831183606c8f5e8c13263454d8a61035605dc1ae8f550efe114457a45fd8bfa2bea302c20f1e06180e77982b08bfb0de42a345bb83ce131a20bc3750a8d01fe0b0807e87e70fcc20b85a986fe24e220bc3f3082e241c1f9848986f224e220bc5a907e6225c3bf81af080a10644088417125a05cc24484430b76247425c8f5b089a0edc266842901ae070c31f861f11b6310c5078067182916ee1f9889710220aec46d45a9891207a41f988971dba0fcc24481e9102205cc48e88db0dca24b42288de7126d15a638084fd8012400a1f9c54706ee0fcc2a3837911010fce202841909fa1dfc05a8547088616a41f985688b530de45304575889a140a1f9c0d907e63c0227ec547091207a427e83791dba2ba22b4c379131913f624481e90a8e0de457d8de70862114457a898d14c213f474680c48a8f151c1bf8369156d151e244840508320da44b88a3906ba1dfc1b881e916fe0342297c5d50a6215d222fcd9308bd13f6530875915e9101620284fd0f12131a27ec4050f1214ba202c40509123b3c3bf8df31b3a2bec1bf84fc8913131c29744058ad210142a381190b5110162b484050a8e139c6ce81e903c21dfc2d48379091116a66ce8ae68ad316a42028547023215a22d4c4050a8e07841bc898d0a8e139c2d48e71086210141bc81e90efe2bd433f88808b5310142b4c37915f5151e20284c786f22be2252c0db076a10ec0d944899ce210c426344058a5e07a43bf81e11b3a13f4202897106d21222202c40510220da4431440589ce39c4218811903d21dfc0f08d9d094a07a43bf840506d22aaa202c67f080a295a27ec87f126e13f44c5452f8a5e2ad22a2c445076a402c74d86928a5f0da449a42bf82ee0afa285ce431d6113f6573840514bd131e4408ae915ea19fc4c644a59022225c48e867f1259122649a81e1112d11c61bf81ec818b037c70440bf817e0312219c401056d))))) (q (q (q (ReplayFast.packedGroup 6 0x175c2b58485085d02362618c27033a3854726834f011a08fc7f0403b872a0ddc4a68db709a2133c58984cb09de130c79984cd1bce37cc7ef81d51c6a03cc12682b51c320aac14f80af06be052463283070076009215ac37701e606ac15a80d91995093614d824d06650ad61eb85a506ee03cc4a684c31d4e069413a8e4d02e205e479082b501be3d542cc86c30fa10ad63e383110fa506b66db84cb09de0e542618f3305a2379c21884cf1be608141bf83791c8e1754758852f0bbe15ac2cb8e3903aa38d41e58c0502a236a40b882b501620f341f8895512b606b44ac43f183560fc43888f6314a50fc63dd83f10f710f361e685b90c02037466b822712d206b44b5460186d225ba2dcc78b0f1e1e440d6c1ad07e10f360d5860d03560d040e18cd70c7e089c34a87d11eae1f4a1a0c0df06d21f6a10cc221059a379c10c834107221a9c25e817b00720f5c0904341843208841668db7099613bc2618f331c1e0fcc2328de70862133c6f9820506fe391c2ea8eb10a5e177c2b58e3903aa38d41e68c051b5205c415a80b1068216e4445888f112a089c06e8cd68b7313b43648cd70b72234446988d70c0223622dcc22711ee23c47df88f886831ddc3b5877b0efa06bc1f84219859a088470783f31bce36dc6f9837706f2132c27784c31e66253426884cf0682198c13a408d9ff2130c6138e35011a351c304834f0c8e08642dc8ed10569198e331892a84eb3fe458984c3033a3a9c0d281611c9a05f40128c6504e9198e218806707ae39ec49146458152310c4cf816d03390d06480899911de0d046b18d651c32337a166c66304420b341ba89790f7a191236aca3b0fbe03644b94663859a0df449e4645800624d45c88dbb1cc600e42ec817f079a0232166c221059a0e541b48d2f0c86198c1f98645153a111c4c88377157519167fc84c306f2391c1bf8697151a1cac3ef872d0b7e25cc113830b035605dc06c81c31986346c31d80f30552369c7ae86450c2d190e4bc848186f2254a223c7bd0ffa298c321835d01b2281c578863f0c3e196c16785970daa111c5758445126d0cce26188230bce1d4c75342cd927a0884261869706fe391c1ca887911ba226424d88fd0f0224244bf8177044e03640d78ff90cc616fc0e183f3061618ec31e863f1b4e19b432d82cd06aa0ccc6af84810552185a24dc3791279088611087f706fa248449f42218fee088424d860f06fe24861b48abc8c1f0da44ba449b8442226c1bf893e844300c43fb89ab04421e2424d87d515320d74519449b89360da451e835d1561126e0bb81ab0c1e07542b6422193561fdc3c188ff121605dc0d7878909361ae4494843107e6237c7aa80d912623ecc0ea863d124219f411049ab8fee268e4c6893a933f03cc2268120806300c41ca47f78fee0ddc4d147f78fee0de44cf893e92bb1e944ae89a893470de44c9499f95e61ffc1ae8a648fef1e2444f460f8fee183c3df42a5951a25cc1528864933b0dbc53a41658432002c25884e502ca253a198c9750356050431e862b10ce28f40c98481066125864b08a270f860d74536499b901a23c44ff88e4933323841138900931b0da455c498b86d21f7a4c3c369151925fe484836311d525e61b7836914e125c6214842b0772319a3dec2d705ba1ef243cc2d705ba1dc20d8c06d10f20b1c1ae81b088670ffc2194833903220a41ae883292bb0d744ec495786de26da4a9c36f1509253e7b883d0929b11cc39349479fea195a4a1c5730565058e15782b704ee162a092c727024a058a23fc9e90006119c25a86bd0b8a0e8c19e8e411cca11fc7884207802a081a49cc0d9146924de16e8e6c85ab0b54320493587263e8201dc161033a00ec01c832a925b080c0fe8616904736a4411819c924b01b472941638a3a148c2d0838a826f058c2e2847d026e376c195491d8406392a301c603056d142624885db0a1124561b48aa8920f0da4552490586d22a7a47dc3691541236e1b48a8891930da443045b385b2232226bc2590b6506ee04f81ba8297135c0a5409d823602722e9c3f312fd0cf62e9833c882f3c8c20b42f39f6e0bca32cc4970cb100f6196803c824f0c34093411385ba044a2fec46d0bf9052e236814a919b175c72441fb89ca07ea465c219065600fc15748c985ba20a2462c15102aa231419548c7844e0d1476d8d65118b17141f9413f81be04fa129c06f04a5142e77e850a918720844bf897d167625e2460c36f14f5060e63e8182917f036416c8ce08b7b205c2de8c00917b179c1eb8ea6917710c44f583f291730b6452147c988b23fda1e7c3cf1759075e7e984cb03ca3b7425d84ef006605fc60681d68b7b205c2de80690aca22da237c46f02aa1f2207acd9701e922d62ec817f067d1fd67468b18827f031474689f8816706ac06d813f0fea02ca365c2d90b32393a105c6cb0fea10f2047cc2304161e6a02ac05501150166047833e80ab015402c8db8831f12b40aa818e887b10f46d648b1868a2a52453c24f139508ce13482330ce503d65d68269079e153c07a46b58b321ad225ec1db0979042e082810b187104260848c8a897b12f475248a38bde27522aac4a30aa90a8e1518dd0913f0de457e41bb862606ea44bcd07132902ae27985f70155193e1cd839d0c9d22462bc82011c5e3e946e048818aca022a04ec2ad013a) (q (ReplayFast.packedGroup 6 0x310c608411d807600c401e81e703c2200c3af8819105a20a44198a071b3a18fc4188695018a20d408c8836807b00ec0ee837913b900ee018803b02da00f41be81e103ce0474105822106fa076410c806906de18dc1f989e9039108661b487e084170dd401e41c9810228ba08ec375043100f6018803b02da082c01e811d03c224840e4822186d225da0e4c69b07e6049c0d8c369133904760f381b1110900f6105803102da00ec08e81e1007a12ec1c981c9044208a41b48968845313bc1a2836905aa2552110c06903ce12ec1c986970c6e0dbc1f984e518ee27ac383887f06d2317c1a28a66839306b41b4878a835b1a6c1b783f318ee0da43e1403d83c2079c01e860f00d207241a28369066100f60f087930faa1efc113803d09de38f41f984b107260b5c312411d82da082c01881e7007606b425d8697072604741b48858823b079c0f0811d06d2207a08ec1e7044204741b48844823b06ac0a0863f0cb603641138ffd0b2e0472110c3690ec9082e018816d03c213bc01d820b09760de40d88229068a0e4c11f82d5044108fe11483450f2a38f41b783f3024e1f2a114c7d712da01a40408a348443257c1b78e3d07e6049c51741b1897607840f384ef0ed216cc413884f01b2217c1138d950c7e196c1678597072604742468b591e6504760f385b303c2335462180f3023a046420a81b118c5082e018816d03c2079c01d8379110a264c0ecc7ff00d2020453241c9810228ca0b6c031007605b40f6837703da064e1bf817682eb2a741b788c7150905b60b6803b02ea0dd40bbc369157505d60b6803103b2264401d816d088e2a720b6c03103b200ec0b6837906fa16bc4bc898b130e0da43de8379147625cc395872d0daa089c6ca863f0726187c32d8cd51ffa03cc2d58f5d126e2ab20b6c03b06f2263201dc03102ee079c0ba881702da00ec1c98192838723840e489228327078444e878500d221e40f383750326367408c80910c421b24624419380d22434470892b012603642218f74807700c40bb81e103ce05d401d878482ef24f40bac37d02da05d401881e103ce0e4c25d8697044213cc43c817700d20de40c985d520360d8c11483450dba223c47188d10392082c0e188f4845331bc0488d7d1b3a14ba0bbc77502ee1dc2110c8790eb6202c4038801044e036466a80f31ab6081e08c852e8327203447888d302ef0d14320417586fa00c4238816d0062130c34b8dd71692076444c88dd06f224241c9878110f2337406c863f0cb61bbc47e897f044e3ff42df8d5b19aa165c44880a9168e354a0b6c16d127d00ee01d890082db0df449d803103c2079c1bc84f307261e0c40a8069121621e447f88df11360d1411380d90c4a12a47bc41278b8a31d42eb8d48810305cc06c8e6f0c7a18fc315861f031e22ec507403d868a1f5201dc81711c222744cc8345140e18f4315866d1c8a064a018c031024e00f41ba808100760dec0b686b907e605d40aa817700d2248427785d91bce36dc25d84cb1b4a05c446683cb069d05de0aa84ad0f2a1adc79c863a82eb22143b48df3040d05b61bd897915fa1ff44f4888307e618dc4c84127810200f401d8375072a0dec16888170f0a2274470890d00d224f40d787ad0416248c0ea893281030df401ec03102ea00f40bb808106d22a42040c22102ea05dc0b683450102089c11481270ffd08a62778db709760a3c68c422182ea00f40bb803b04330da44344175807a05dc0b6803b043205d435c83f306ee1a6c4b64175807605b40bb803d04320d140ba86b91cae0fca10cc8851be60ddc3b48207904e213c1ae887c807b05dc480803b02ee205c3c28999007905de0b6803b06f21ae41f98177040e055410c822100d208a427785d51b6e379c25d84cb099e177c6d2834f02e20f2a114c369151d08861b487cc84330fcc1a28eda840f0dfc103881d0ec6210c1ae885b1be62172103c37906fe06b42ea8df31b6e379c25d852f099e1a5c2ef8eb1069e38e40ea82070432206c42586891099086611388251985081e3ae87610682089c66b41ad86d2219a0bbc39505a21ae41f9837906fe05dc76f81ad11e21b7436f8775111e234403481af0f5a300410588ff11ea238c0e1cf5d11f106b61bc81770d720fcc1bf8345035a089c2d78d18835b1dc4445874d11a505de1bf875b101a202c400880702ee06bc06c8815038636dc31f84cf0cb63ac42cb868c82db00c40d6816d1539049e0938080835b05b401d88831a5e089c01e87fc82db0de40b6898711f905b601d816d06f206b46978227007a262a0d6c36910c905b6409878111ba049e113803c80a7227c4d1403b80620884166803b06ea2f2a01dc2cd0442383c1f984651bce08640d6803b07221a9c25e817b0072014c26a408d844e15dc32e8ffa807708841668e0f07e6119410c81ad1b6e132c26884cf099a379c6f98377129a081c04681ad1b6e13442678de71be600ec1148e3502a20ddc4a684c30f82049c1eb81a504ea05c43888a2a80770e546db84d1099e379c71a816d18ca0d7c14f81d506ee253410384cb09de130c799803b047e182c3ca423f99ae089c4b6416d898622f2046c4ef098611840b6808c840f310c322899f04e905b658984c3049a31941af827702da128c11f8dcb085d05b627784c3034a233401c8207132a05b2126c5e70942) (ReplayFast.packedGroup 6 0x9643cd40398bb213bc08c83e10676104401f879a805f008401d80150962003412580310aca0cf45e387b30ab627ac1708375166e2224791852d028e3c8c59b85d909ca12c423384ef02320e9c1da83f506760acc13c8581029a1e6a010c03b002a2f1c01882e1001a0dd41be837b0962059c2728eef13d6119c27780210426084401782951f4e060401c84ef1b3a3d32017c21113d612c423381fb0cce146c29085dd0b6a130411882f5005e13bc6ce8bf30676371a010c0c9004210cc59b40399b1a195c1598677050900be056844d1e59008627284b1019201547498232802b00c4170803b001a00bc1bd820f002a0e540f3837d007200844a680810ab626542df8127064a3c2c7e381410af20ed42f1414183ce00c410784ef05c23c0c15885f91b1a17cc795841a824f00c4170803b001a0e540f3801506f60df41f9812706d221a434d8976824f00ec00a802f00620034170820f072a079c01c8081066a30bc2b2837b06fa019c44e81c30f09020601882e1072a079c1078eab16d22f0c6f08f091b3a020205dc20f05c20cac01e8f0b01763e044658f471e0502067408d9680730cac19380bb06720cdc19a80391f0900be00a83f3001a00ec01882e106fa0dec1ca81e702b206c4040401586ea003601d803105c200bc093820f002a27ac00680c908fe00c4170839503c227ac2588467041e13bc0648d9d074a10cc0a08bac801b083c1708c09166e00342198db08283083c1708f4d0332365a00ac031024e083c017803b05c20e540f38141002a3c2417087010aca3a0200ac2e1072a079c1078c09001a005417088810e01050601d8127005e00c410782e1072a079c23d8f090e023a0401c8d9d0062083c17086051c3237847884127807600c4170839503c200bc0938141072200c4170839503ce1ecc272855b03c213bc1458be51d62159478f8145166e3e2c338414593d622244a1816c8283049c01d803105c20e540f081e707e605041f98031024e156c01d84bb05c20e540f081e7005e0a2c5f282051d6215942e785210b462fcc0a4814506d225820a2c1450ee505261b783631335049e01d803105c20e540f0802f072200bc01d803105c20a2c0a484e5024e14240fd8b370bf6146c290816d93d612c42d18bf3089a051e6ed80c8824f0a2c01882e1072a07840f382bd1ae227ac23384ef024e3b0c760823b05ea09a43d885530795049e27284b108ce13bc3338bad1dd6051c2718f2b07f60fd40934149807600c4170802f072a079c1f981e102da0524476416d86de097a0a2c88d1012239446782bb11d102b627284b108ce13bc0fd86670a4216d470c80ad024f19e415940c989ca12c40c9800b129d015623384ef09660e8c14a8ec11d6a3f1c14283fd16d100be01d803105c20de402a839503ce0784064820f0aca25340178145035900be25d855b005e15ba064c12700760154018855b05c20e540f081e709760de4277894d02da119c27289eb067a071c064857d0d0e11747e284170b8217c4296821107c60c0c72e41c7867a27ac170837909de046435e802f0b4a07f432f83b50be214b4270835b0b0906b62b0816282db015401d803105c20de41ca81e107e6079c0a0c08106de259c34d8856805f139c277856102820adc157802f07ee096a0a0c4e709de100c1fc82b1040209dc1ad8e26824f01542b2803080ab00ec09381410062083c170816d035a12c427281650ce6152c2a7805504d106b601882e1041e11ec7848e810e0105b6018820f05c212e40b681651b3a064e27284ef0d0a251c1e8416d80620b846ce820f08f6158c7858d8d02c5052642a869b12c905168028568828305b401d814903c2049c01883791d8a051410985670a9615340a08158828b05b4762803b029207840938379028a139c0ac84b109de119c7758667046e3d3400a8d70828b00c41708ed5028a286c00490050e0105b601d814903c20de46ce893f06de072a0acc3f3127e264c34d888482933d2401841459daa180a0a0ceeb0cce05146dc4127807600c417081e7072900ee01d8141024e0df40bb414186ea049e01d8141032600ec0a081770062052401d8141024e0b841ca85610aca07b45a4855b0baa262c1b4872b0e5a25cc55689951c3616a40d584a50b362aca0a4c03b12f205061bb803105c205240188159024e0de401d82e10cc215941f9820f13221ff45318aeb0356050406c82d9088a12ac31d8f5f1b4e02c43118357055d0566240803a828306ac0e38141127105260f68394824f00ec44f898c823b056450040818f0a2274477881702e616f201ec32b02920c9a01dc93d06fa24f41bf893d113224ec018856506f21e0446e890901b206bc47e891f1f660b64222863f0d5e00ec3d6881280771bb43778dd70ab616a42cb85b08063020401d8031007a079c0f0811d02da0df44ab812707e620e44a586370f4905b6040803b06fa277a08ec08100760df445b4081807600c401e81e1035a05b408e894b0f4a06244d4895d0102367445141ad82da00c401e81e1023a00ec0e4837917ca06b40ec83691289076631b836f07e617141b489ac83931e8c4d3894901020d747c98d9d13ad06b61bc81ad0f0d05b6018803d03c2047401d88a5110e1db445080d9140e18fc34a861f092622ac6ce88ad08863d5c50788af00ce11346d08f6513d6))) (q (ReplayFast.packedGroup 6 0x4e6008895082570044381411f8022265205fc0111c35026e00885f0812700446d7407f802214b2012c011004901de03b862d0de20fcc0388817095a01d417388b705a207a4491806f107a24ac358843f07921a0433e868b0d5a0fbc2d883db0b2e1acc2288a110a0501d60f4839480e301c4173901680e301d40388077116d01d603881e300fe0de40ee862d0de23f3c1ca83f31fee1dbc267813900ea17ec0ce80770b2e054445688ab078e22ba03fc3791e4e01c40ee407780060dc4068407183c6000c11e809300fe130c7318077034a067411a817900e204ac0a0809b0022000c0688299051a054c05f8a250af230fc1278ca8813700440a0800301a2024c03f81e3098601dc0ce8e63047a08d40d2817900e204ac0a980bf023e0a4404d814c82a7145c7bd414d98b634c41248d3a8283000c049807f03c6130c03b819d1cc608f411a80710b2204ae095814118f209046344141849e090c6b1412b98c234dc1248d4a823f30f464c8249194101fe03f80030b223c9c029407f80a601fc80b81e3000603447fb8133017501fe80b823d00063fa429b807f043d024e11e80850ada405c04281391fee047c0018092823f000c33d811f027204ac0688f0f0b0620444b881410dae04e4095814d081e13a478c414d82561032045c003011603420a4c2a71ba1051e00886690b1a14942b985a8828b000c05d80d08283353414c8cb881e3000c2c84017802e1b841b7871a81c7033435f404b840207f4791804a802f005c067c00306da034200bc01700060344292820103fa145c2c683530d7e0e4c09987211bce1c7a00bc705002e033c1bb8718802f1b0400e80170dea03b406c800301a2149410081fd0a2e163461940cf800603441b286d88197143c262408980222c9a011c01104023b5a00fcf1101c63fac10f401982661afa008c0110732148c293852b003e147428a8089000616345a684b10de2139437486fd1ee20522008c0110032032c3a787571076008c1bf808881971d5c29185150e961d44001858d0df9004600c87470a2a0fa4291858b0a4e00642e480f100220e741cd801f000603441408d7505120a446c18cbd1e1a033a044c0190e8d008e07885270736145430a80151b69006600c88410eae006407885230a2a114425d87250c9e0e2c2c585d50ede379c25b811702463cdc194401b803618ea00cc0cb02821b3c06586c700321b8c0a8839902aa054c3a086e70e39006600c80110282051404480cb0a46149c295851d0a2a1bfc0348022828b050400880191102032c29185270a56147428a86d300472d34065814101e20e6400880230f663d940b48735189a11145a18449189d032e28a80030a4616340018523003e0a0400880cb028a253439380d103a205720a2c01f00060de413e80110196148c28a858d0652052413182ea828305040a28147029a000c26180f10a46147428a87dd072a164c0ea82df029105360a3800301a20dc43774147828e0dbc3714147828a050426183990a46149c295851d0a2a1b1c371871d08fa2d3407883990a4614543ee87390b1602d42218cb9196e11347f94145828e05140f38756828b05140f841498a46007c14086be828b050426180f1073a148c1cd801f0a3a145400c814501da1bcc2178d9f09ee16842ea822b069e1ca42c5814905be083c140832882930e7423480ab0d7d05160788399073a40020a0c4c301e2004400f80cb019a000c0a28141028f149c0ed8712828b004400f84c3019a03c43ee875682832fcc0f84127880615ba092caa5153e0e84550411989ce1c3207ac9af11520d844e040c999a60a6464740bb9a2a0a6464b40ad9a460a2468f40938cd214c4348408b8906285c1a9403b8906312c1a9400d91461e92001c00d05ca3eac001401b9b4e18cc7ff83eb0d1d000e006808b03d2006c0f1803b0c860da40018abb10ca25cc63b869b07e5000e01d801b001a022c0f4864305ca000c0f1837906ea220c05d820f0ac223140b180b1132202060d58e870d6d006e001800d011607a40f1803b113224f44098173124e1bb4377837911ba242404981af0c763d541b18da7125e23ac7ae8c77123e107c1f940038076003404581e303d202b400180c902ee003406382e518ee0fcc1be801b041e07741b482a48037020400d8f0b1811032601d8379001a022c056812500060b940638f2303d2078c44183750176083c78180950b0e0d5c1f285bf164d02ee53189dd0b5e05d2001c0ad001a022c0f481e30076226424d8909127a204c001800d05ca31dc46e83f301260df4256863b0c7a23f46d38651017622cc16b8227068a094c31284bf123d02ee63b83f3001a0b941bc80c7041e02ec04086170b7e006c5a340ad801a022c0f480ad12f202b4006808b03d225fa056c379001a022c0f486431279022e5bf800c8103193415b405583563df201dc00d05ca0e540f48052807333e418a8317061e33da018c7990d76037444a402fa00e368a010cef11dca0ada00acc6b08e6151a006c03105c200ec006801500422f1c4f589e9041e12c423384ef02ca03246ce83a501ea00bc7a681851d0100be233832b0966365c04581851e99008601882e1007600341bd801509ca12c423384ef06ea2f1c0108a130ab61ecc19e85d90aca092c0178f8b052a192c23b852d1f8e37dc01c80c90422) (q (ReplayFast.packedGroup 6 0x301a03cc0031205015e26e84db04d60d7c00180f5182e0d54481400782ae07f423682d100ae0bac0008007073a0b3c03c805100020c7c03e8355182d01f6028800105a20b3c116800309b6137418f835f13820b743ec400789b613740288157063e0bac1af800100ae001c168804d08ce125c24c8b3d16520ca41d3835501e208b45528903138205540a18861067e01f428242eb80ae014400380c31a122d1202bc051000e013402b80c31e262d1202bc4db09ba01440ab831f06be000424c8dab000e13642658289045a015c59e8b3f16520bac1aa8251031620ba02bc05102ae136c26e831f06be000414481e3045a0a24001805682af0c240ab80c30002303c14481e318690c26391815684f307f4236849509160f64118807881870134069407980f2030a0abc53700a201340ab8c0f169630d40adc58f03ba0a440004157800e2d2a0a1c007167e09143358b3281eb050c5a240518ea614dc5dd8ba901ea000c02840f58a6e0e8c0ad804d08d6119c13c83a70aca00042e68f1302ed014629b8bbb00a203d44738b83062e309207ac051091612541ec84991b56055c61a8051093236ac02e8001061203d412c85650dee29fc612430989ba136c235846d06be0e04183415783de11640f540f588d6119c236830901ea055c4298a7b14d205541aa8b7482af119c1b0815710c20d1c5bb43a3892a122c3a983d904be098c0ee8b9f000604ec177415b9b9a01047dd85370aca119c23585cd186901361d2815b009a14dc125404d82b60e9426c84cb0822097c026415b874a0e8c229845509b2132c0ad83b5082207f426d8467092e1264118802d009a098c178873d07e617ec0008291057a2ca47a2893d0ca60554441404d874e01321dac3a507461154201822b04c6214417d415b874a0e8c0ad83b508061c8c17d43b582b6000418e83a5043213642658411074e14f413a415b874a0e8c22a84d909962144208838b0aba056a1d3c29105122ce21d2c4d909960e9420881fd08d6058c00183a308a6156456d43a583fa11b424c8011074a01f46d5800303a2072c0f184dd09b6119c2368ef9063a08b41af8c0700af307402b8b1e874b078c00183a308a611540f98b9e8747136424a84cb0916102420583d9073b08c40f1439b87e621c2146c0f306620a341488299199d0a4e59c8293165d0e661a58002872f00041488b2c871b05740014271893212542368270871714f402281b686f70984001436589de119c272823e851b32241468c8686c703ac05d425b846e096c11f435b996a0a646a5423f846e08fc4f181ac86a715e419943458356006c35b4321990a376419043438686000c514434386e2233a084c52902110b362f582cc806303e401843418872249219dcf1706e50ce64968016866f10e470443358456000a060c20101810276020809c866706940014203840616dc03f4159893a056213ac91d04e90cc62e387f90f26037c3df431b899e0e5a189c4e5166e1bac7968ddb09060082188c369060728dc06e8aa286031b6c46a42fb80020b3e1448c0680d70b3c0358905121d0be648a891885ef0ca4141837285eb273c458887484e7244c21d890e84e3019401241b99b220a0a085cbbd0526301a081c16b11ce1f1453d8a7914ee1a4c23784411a1503fe08181b9021603fa084c11f04e103fe07f8c488207040c08440059bbe18bc17b82f9000a1434139414182820d7a085c10b05f606e2175caff1602138a085c2fb021503062a480c085d310741f342cd89e615ec75841058efe1f8c1d087e481ff041407f8c408207040c1664109991a043408442e59ed21d9a170c0bf09c50b5e278842085ab089c7fd42cf9192203a166c2fb191a03ec65742c58a6e097c1258328857b14f458e42bb901e239c1a188f285730ae448b426d86e209b215cc369154d0a1e29e814684db0d9c4814181850e060200fc287003d051e143826c81a30a1c0a340218042034201dc2870075004600880d08007000c06842b79efe034215ac2870a1500de143803685670a1c33442b1850e1542157c28710c50ab614387a885570a1c4a041bb850e06ea154c2871d050a9e1438674854b1844068416382c60342150c2870c910a7e15c80d0853716ec0684295850e1ba2147c28706010a0e1438ed885030a1c18d427d850e0c4a052c0a501a109e6143868284ef0a1c39841a7850e069a13ac28716c9097e1438fe884a70a1c77f424d850e2c6a125c28713cd09061438744847f0a1c721423d850e3ee211bc2870b0508d614386a48187030c068423387ca0342118c2870cf508ae14389a484530a1c5704223850e3bf2110c2871641087e1438b24843b0a1c75f4219850e2f72109c2870aad08461438dd0841f0a1c141420b850e37ba0fdc58701a1078e15680d083bb0aa406841d9850e088a0e8c2a101a1072e15380d083930a6c06841c784ee03420e1c287043906de143821e83630a1c17441af850e0baa0d6c28704f906961438280833b162406840bd817a03420ccc53b07a20342063c0c701a1064e1c28adc830b153c16241818ada367431341779b060a5c65e40c18afe01fa008c0110181023e008808e82eb00441c6416d8022225a0b3c0110f35059600885a882c700441da41598022196203dc01100f5054e008849e81870044061414d802206020a0c011036d) (ReplayFast.packedGroup 6 0x131c065854901820b7c35f4051873621b443583c310dd01364498911101e2354489817307ba037c21a8e8e809715fc2b983728093239c1a18a790f8a0d744b140459d62372c4cb87b50a220cea015c1cf03d5009e27981cf0676399429b8164803b0b1c628401986d21de200bc0170fb2270451b8aa115122a8c181808c802f005c1b487a0802f354c00b8027088635b41aa8d78802f1f3c3ce82270f6d003e0fe8201002e367429786bf06e6003c0978edc802f08040fe84bb002e012c1b981270a5d005e10081fd0976005c00e81df08ae140c2978018803b12ec1bf87fb001e2fcc39986cd0d8a1cec3658708802f005c25d80450e6601243628445001e2fcc015804d026e1cfa007c20103fa003c00e852f01c5013639984ab0d8a1be439d844f0d320ce2024c4bb002e0114399820103fa003c28b84570a5e0eb46cd87370d7e1cfc21f83a10266361a022c0170a4a08040fe801d0a3e145c2ea80031c8e03441a7816d0d7e0b9c154402b8d8a1cec37c86cd078a1cca014c3690fb1009e47d891080271da4009876706f20d9c3b2401380061d9a000c46700020fcc3918467000a3164000802b0916132c00984d908221064013802908ba04ec27f40298026119c0028c59000200ac13184d90996104420c802708a20bba009c467000a3164000802b09b2132c2088419004e134c24a84970932122c231845b0052004c2174027804e2d12015c1dd000a0acc16f40018e46000401581dd04da0e4c000802b03ba2f841cb400180560114020873d0056077426e84db00020d7c024831f04bd01261488b4a808b00ac0ee853d04c606da015c02b08ce132461a402b982e3074233800518b230a426c84cb0e46104424b849900560004209833f17ae0cbc02280f51f0e23d2022c1c9043230d2015cc1708ce001462c8c2909b2132c20884dd09b609ac0a1835506be000c092401384c61ed2003c8b90efd001600283d3000e001401582a30002119c75481fd042211ac0b183b1002637ec0018499005a153c2ac8087008a36ac74f82f505fa0be2022c49709320c7419f807c8057001c00980050422000c02484671d52137426d84d908da132c0158401018e3c64022804d02d207cc5ce8b6b160e2e445ca810d031609443af404d808a00142338f19000e084401581d11bf6000c26e84db1fba0c741af82b8808b00142338d9d1d5100ae0fc800480270014108800308ce3aa426c84cb005605246aa82ee800f001400984671d5215940034013800a119c7548d9d0aca014a003cd9d15b5001602b8005000201740288007092e126418e804d067e08b40098c31030a01e402b8005000201746038051000e307418e804d092e126419f822d00061564104822f16c62c7c161825113410016028800700f20c8c6078c2500a2001c18e804d00ae08b4186832d008a07f40028c1703c609ac24b8499067e137426c846d005a153c60c8df10ae202bc047809c800b119c2368355000a19bc0b48189069901360288057043608b40018007063a07f426e84db013200041af804d03c6307460b835515522a242ac832f161604545eb409980f2014402b822d0006001c18e805d180e307460b85af03ee2f5a026c1fd009a01440038323063a015c11680790b5e026204ecb1516ba0944080409984d60974001802d00fa0f5c61284db09ba09ac1af80c30132027459940c389b61374135835f17f639641aa88db11e1027626d84dd04d60d7c04c8bcd17a62f541aa83ed154102661228f3080fb01f4043cb3f17fe2f3c58b8c210132091c0fa407d8006021c03e8b3c810f136c26e826b06be0d544e08a891cb20cbc1288b0c80fb2fec58a8bcd1832041c0ff407980a2015c10d822d0006001c18e8045009a07f426e84db092e12640e581c903ba00041af8079067e307460b8b4517ae0d541978a8b1372009c12483d7163d01e6233846d092a122c2a78b0b01ee0bbc2d783d902763af40b4405780a2001c18e832300ae14dc13a4071968a0a5c603405780ae0e9c0008007008a07f4235846708da125424c848b046214dc06083d9036e159412c813900e205a4043807903ce014a03cc3a70002136c56d844d097a1884138827b109101c6233846d08b22b6c038816880af001c022804d03fa015c39182fb1c22028413c811b025a09c412c822a80af001c1c58263000e0e2c028831d009a07f426e84db092a125c24c848b0462184c016825907b23c4c04e800106be0a245fd8c0b179239645ac8355059628c2003c05109ba136c24c81570a820c7c00380791b56015c03e80c30e460aac000835f17fe2fec2b2850706aa219a03ec057000e013403e83a700023c4c603407d80ae055c03c848b092a0f642a0804d04c601f4178813b165a056c5cf407d8916125403c83d904c6015c026807d035d050e1488b4480fb03c409d8b9e80af0144116800302ae126403c8dab000e0c7c26e84db00ae030c74b800106be2ffc5fd850706aa218202bc00700ae072402e8c0680af13740288157093201e46d58007063e136c000835f00fa077402b407d97fe2dc45fd8b390a0e0d540de880c80f3001c0288157063e137426d807d0e2e2dc45fd823100ba078c000835f16720d540de807880fb001c0ab854100fa069c603407d800e01f400081c9180d01f60288157000e08b418f80571d2e)))) (q (q (ReplayFast.packedGroup 6 0x1754010800505de12ec00780251d62032c263802700be0bb42798007070a03840f585650ab617f413180c100e61afc016817d002211743f78ce8805b12ec0078021000a0bbc0128eb1070a07ac2ad80730baa098c26380cb01821afc0588f950aca03841c1805f0b2e099c1688be50ca6319401f8093063605040d484fb00ca10c41d9802d021e3d7c30c8e7912f900b63db87e70fc606cc3c640078baa2f94010800505de009c133800703b63fc41c4865300533e5469a40278976140c2b28460804b17a42f58088803312ec002838717ca003c2ea84f31d62073c0e680cb098e2f440008f911776030401683250bf21afa00bc021000a15941774007800a008417782d117ca23240148311000e005c0f5838711b5005e46484bb002e13ec21880191b3a241403584af0222186c30e8da70c561cbc73a89070b8a0eaa00cc56508b9005e27384e511f6241c1d485651209001e00282d109761ae46db8503120e139c218872f11f6122434f400580422f9400784f3008a014400284cb099e134427384e51d62001c2df85c302560094264832300321aac26b832906be010407582c9019a08b4018804f070e3f6401a801709ee009a01ac329059215d41808ce080630e2445a81eb1fb2009c2ba80311989009e7978311119201a462340258da20dcc0508fa31b1a0c9200cc4c90d560d7c00c4007800a133c75884e709960144022802117ca175425d84f30a9200943a9800704a63d4c6f4829b0016169c60283850096016c02c8034800f12ec2ea80250ea6001402884cf1d6215242658045004213cc0038329180a012c013805900b703fc27b816e80b30dbc3e2402780a200142678eb109ca001c01084e7004a01145f28575004e0e1401a404b884a029c0e940358aea235444987791222110c45f8e391afd009e47383290992169c1828348800f009412c8565000a13942738021004a0104066830517ca132426784d110a20d7c0588045000e1fec013834911ce214c53b87c514f20ea453d40278aea00641b482d9146d006600c87d8800f0e2445a81eb004e15d4003846f05ca020437d40279a3a0d24534402580a200142678eb109ca1524273802117ca1b441b9804b014214fc77184fd067630141c18f65047614cc1348dca800b014425d84fb000a009436883730142009c01a82e9015500d60138051004a0dcc3688005097613ec1fc80aa804f014401283730da202842ea8fa51d6217ac142402597ca15040028db7097613ec02880450042003c2ea84f3004e156c2b28165017e00d419480b10082364402c845d07f2138c0d481cd0296016c0f580251d7205440708ce10aea1bec0c181be80b32fcc06640358d5610740554027804e2f942a0800f097613ec02885d5012e094c14f851b02ca0d3c35586e51b41009e5f2800f0a8216fc25d8021008a01446db84fb000a0c8c01a807f0bbe17b42a4802709e6017473240358a3217ac1668165039a09940608329008207ac0a981a2800b01445f2800f08d60894299803501822eec02582fb045a00143da4051840e014425d80571b6e14c40228021001e13cc02c85ed017e39940e7805d9fe207aa02cc5df00e63ac202bc4cf0cca3ac2028cbe5001e08942a48254809b0a4c14b82991765011600180450a620342022c00306f2003c15a837f00422f94279808b06520bec17b8541066a03ac0dd80a30ab6139c170402180ae008403a8044804312ec22b852f00ae2f9427984e513d617146e28fd300a2114414586a306260ca475880210afe0bca022c4bb08ae14bc02b8be5009a0e147ea81df01d236dc2678eb1098e032c2e78059008a09b4116405980960cea028c4bb1b6e04c427d404d8976115c297805717ca003c2ea804d0ede114427d84cd099e13440738eb10b3a166c08f816b00a20e2419d84c900b20ca4020828f017a00940a6814e80b30cec07280631e6e04f421484a300b101461c1800f009a12ec22884fb099e3ac42ce8be50b36047c2658de708ae14bc02b85d5040a3e6418d80510da2028409481170f3e36841a7405197ca003c02684bb08a213ec2678eb10b3a166c08f85d50ede132c22b805709e63aa406987531eca04f421284a702e2014415d88e7101e3a2c0414051809a1dbc00784bb08a213ec2678eb10b3a2f942cd811f02d6115c29780510ba60a742378d0c80a3071431d8da700a2167c4604051873621ac08e8852809b12ec22b852f00ae2f9400785d5009a075c7e9838909a23e9426380cb0a9203041b984c90125013625d845717ca003c279804d00ba133c26d85ed0bd60a2c05c811f119a05c40288061038a167c4834061918625ea02ec04d0976115c297805717ca3ac426380cb0b9e01744bd882112fa174c46183dd086a05542568dd508b2343c05883230da1017625d845700ba106434d886c80bb06ac2ea805d0d6e18fc2cf869514863d5c566405d908e121c437404d8976115c2ea805d09f6133c026405d88b212ec22b875480af12ec22b852f17ca003c2ea84bb09e6015c4f58de709f607a4091812f03be132c26684cf09a23ac402e8c03098e032c2e7856500c203040d880af0d7e132410681670ca9017602b84bb09f6133c7588de7025e07a47fb8be5001e08142a48dcb05be0b8c35f824106b615fc08f83710575015e099813b08b211446db84cf1d62) (q (ReplayFast.packedGroup 6 0x5cc56c81551b8a132c22c8acb09de1694385801f0056019c01680b1016e04f41718027073e3aa434781910d321fc4737802904de272c1278cfa805312ec22c802d016202dc09e82e308ae284c2af85af0051009e1608555004d00b60d58fff0c6a1a74397402b82e605546d2402982e6055409e81b1004e0e7c75483d50322330467d88a718a5009e0b98027139600ac01481911ace092463d402b86a232941248c4480530fb46c58d6918fe07741218d4e804f33ac67383ed1921007e0d584ed01ae006c73740199dba10546d0811702460c643d3832880232b7c25d800f0fda115c565802115b22b0c25583a100221dbc22880e910ee13ec4c281550d1e13340d581730d321a8435487f10c0e02c405b8e6f031e035c0338429027a10ac1dc82df014900460108ad915be12ec00787ed08ae2b2c1d0843f0956282c569400f801e21dc56f84bb00222b2c6ce8bf315860064569401180422b64007887702aa110c015400f95be12ec00f8749001e00440ed8e310fd2139c03d401195be12ec0108ad9003e003c2ad85610e9226140d5802715861114255801102a2058401483af1596139c5f98ad306e200b45098e4d152e174415f402d81b6047c23a83e103f61a6434f84110c72187c05885ad021d00460108ad9130a009c56184ab15be12ec0088067005e2b4c5f9802d159500be22280db0a8a16b409a843c80232b7c0078eb9130a009c56184450976008456c801f0ab61d24734865302e205e4720811f0b7e00b45658bf307c22b4c059822d02c6004415281c7181100b605a8b72804f003c2b28ade801f03e456f84bb13a2003c016804f130a00bc5618d9d004e2b2c266868915a6367c22683b71dea0bbc773402f81f2003c0108ad915be12ec255806d022600c2016c0f913a2003c0108ad9003e2b7c25d815102c200b44c2802f158612ac036802900632b2c5f98ad30682395421e402f8042007c0b0815115be12ec6ce8acb086e2b4c0ea844d076e066c60a402d8976076c3f4817b1d4a048425d81db0fd20f5c752402b816a12b40174029816a0c82010c4e515be12ec0108e1713d61ae40148dc508ae04ec0988ddb033100a656f84bb09ca008423c8e17008e27ac0148bf31b6100a635c8adf004200a44c281db10ee1fb4569802b00322b0a015c9eb00420f3a014c6b9038207ac019838e804f3d6c6ce8ad30d122b2a010cadf0b8a007e1b78a8080331b2c52440138bfe0f02007c2dd0fd90036006800f0fe601a443d400f801a17bc0378012800f03ac001400186fe000c00280010922176c2f08007001e03c4093856f17e60ffc1bc823500320a3429c84e70416086414a8e9f0b9500660078003000212440788379046a139c27f812707260d2a007c379001e001c00084a109220dfc001800501160064107823d01aa088c21783310191006600186bf01d60e4c5d1400f8002124400784e709fe001c24b800309e60de411f83930bea0ca46c882f6801f0de40008003000e03ac2ed80050032079c00f8329047a083c0d6828106ca0d64007401f87260066003839504c6000c075822902b90006000800780ea18b400287aa800300840038511003e00641c9837b00420e4c00c80070a22007c001815d00060004012c78901d50006003802107261ae41be851306f2000c000800509e603ac415827d09ce0c2c6c8800f0515008600c80070a22007c289837900060014279839506e60ca417d837d03ce1504141854304fa0c2c0758bad001e139c1458d90803f0de413f8002803314c4003401799160a24644400786f2000c2798019000e01d41ca837d03ce022c00b82230bee0ca417d82f701d6139c6c84017800a17ec15684cf0bd20a2c19482f701d609f41858021001f3c2c74f400780060064003800f002e1c8c00f40178bee005a010c4b113d610040da4017800e003c001800109ce005c00c84f307263b3c00181b90719007e6ce85fb0726201435c8c58801f005c0018019001e1afa00ccb1d028e17ac2fd400f800e139c00b837f000600141c98ecf0a02112420180f3066230ca003c00701e2005c3d78002800f003c003401786f2000c11182ac801f000c15582e701d5001e00384b106f2000c002800f0bf60df42f485c90516098c00f400f86f20e4c007400787260de400184ff0a06133c2fd8007001f000c11180f102b9001e09980ea800b0084002800700060de40d782b504c6081406883930d7e37cc075400789761754002802105de098c0078007004a3ac42cd8be50b3a047c5f984f3040a04ac1018bbb0aca0cf40c680191bce005c25383b30052009c01c815106de243c4888083088620fa014c10303b6012200cc5d50976003c010800505de00947588007040a04ac19e8bf30aca06345f2859b0b3a047c5dd820304c6099c21882d70846005c00c88e70f8a29e453b870f14f5006601c83051b1a0062013c0590ef10066716830f062a317464f8d4519a203ec0824017839e00ac0cb80390091001e25d800f0042001417780251d62131c06582ed17ca1754279802700be001c014817b0032073c00b84cb09ce139402b84a70a92173c07e8c05045a13f435f402985de099c1c481eb1cd205fc0144007800e008400282ef001e009475880cb098e165c16883850aca156c13180c100e61afc05889130ef2224c1398f62800f) (ReplayFast.packedGroup 6 0x260008add0baa00540058fa5148a064c54980090e8626041b780070b7e04ac56780df00aa18fc34a865b018a0b5455f856513990056000802115b90046008801480430e0c15c401580022b742ea8743004216fc2e1800b03263e940f88015025603846654011800200340638021056e004422582b9000227340118adc8023000400680c700420adc4e68add0e86004415c8023832629141c18a93000200244c08acf1b2a037c31f865b05a90086004836f000d007e0008add1c8e2b6a00cc00115ba07bc1c282b8801b000456e8adb0a5e1754563800d0012002c1c281ef06de2e840038873130231d41a28ad4802f000456e8adb0baa3e9425a84bf098617946e580c1006208cc11686bf05fe3e04195401380022b6c56e85d51f4a16742cd81090e8601fc08f84b5098614c429b832b064e00f41ab8f810d7d00462e185bf02563ac426f8174801b000415c8001158e000456e838315262b6c2ea8fa5148a0e1426187430012003453e8e470b8616fc09589811f822b3a006c36f0011002e00082b88013000448b4007800229f2001c035000300e4001800100ed000e01c8009000e000c1b983930012001c0174003800e0024001800b01d602ec004800b000e000c0758032801713bc004800709ce002c27780030726096c24584fe8017000c085825a8013001c0788009007213bc273800b01e2000c1598d9d1eb20e4c6f9400b800601340158094801300e407880070806101c00180130f1239c44f58bc304fa3e02003c00d0726001c0088003042214dc118822b036e002c01b833306a614642bf80090ad63d9401d40098022000c29b81b70012001c00583330a3208e42bf8353006e00641bb80ed0052298a003c039003e001c00880030a7a03440db800b00120a1c0788335001a07843cb80ef0726005a00fc011066a00341c98328800f0034001801100a6079c0038053000600441088295003e0084194824d0695007e00880030422014c14a800d0e7a0e4c00181770006150475581b70016007a010c3930019007e1998328801b000c00881af0729001e15585410e2a00340038d9d0122320a008c263072a008c0018011013e0a0a008c02310a2010c01f801906ee0dd41318023008200dc0018025008a0d7c105801f04960c7401080471c8208c400880270316220a023c7ff14ca263c16980d9043a3382022c0030086098c01f8019006e07f400f809b0ab62bf200fc541003d010e01180f1080e065429e8dcd007e00641bb803703fa000c0f68283013e2bf40ac855b0986179c18f8092807f008c00184ef0026085c14180eb013e139c01f8047024d00fe01b80030046098c1ca80eb0026085c02080451b3a0ebc2738283013e028c13e82af10a207840f384ef03fa0bec021840909c613e401f818706ea006201fce651e9a026c1de8d3f0721008e13180370006008c01c80130092367410a8395007e078431080178e7a005c1b88784802f012c16d801701b23cfa025c79513120b6c00b80dd1e7d00de1bc8018804703c40248037072a085400c837700060ca45318afd0ffa008c12b819f0f4e00a2011c329046e012c31080a9043e3b4c011404b81fe117c231855918cd01260018329046e01c4277825b072a13dc0f082b1009225c401d4049814e403a023c48b054101161df8294807f139c5f9844907be12c4759403b80060dc43598d81052e32ea01cc01906f2000c1b8893c806f000c00c8379127a0dac5424027804e31ca012cd73051235f2006c00301d600940008d9d001900960128002806b2b742f682b880632b7401885ed04d900c656d8add0baa1d0c2fd80370afe0ad41ab8eb7006202240d84031806e2b6c56e85d50bf6088400582130da200d456d803715ba17542fd82b506ae3adc2bf8030806f09b456e8adb070a00dc2ea8e4d03de02b201bcadd0362098c13686bf070a290413040358a6e06da018cadb0e860222011c201084e10b41dd8022805b003c48d4013800201dc009802d1be600c400180eb01e20512018c013005a37cc07886b9000600e4162402d819e00b200ec4e70a01004e0018035054e0074009803700620e4c04a4037806a139400182a70962000403b8393006d004e01a81e7000201dc001827d002603aa01bc03b1dca1b4201ac035006e00e601c801d0006076400581a1066500e600e800303860764005824b04c6000c1a98176806f007400180350496097c1cc832903420af201ac393003a000c01c8037007203c46ce8035024e12ec7624039806a000403b800300760dcc00581a1034900d60018d51003a000c0788035080600de0188094806b00040788d9d09ce079c03b80031ce200d404a80370302159c2a78268806b000c018c5791639007629b8531003900b60008a86803b144c0008077000614d42998bad07e600c40f081e702d600d4058827d01d6367401b8039142615841838cfd11de215c0aa87cb005a007201cc3f3000201dc4c988850ffe18dc49f4035806200ce1c986d08063000403b802f80060d8c27384ff0916000c27782610057096c001402989ea13aa00fc01f1b05009e1448c6c804333fc1448d048033000c1b883670031007e1448d74802f005c1488cda8033242c48480051219003e0078adc8023194c118832a801f008400787ed15be12ec22b801100321f2443b8fd5130a))) (q (ReplayFast.packedGroup 4 0x1fac2ca8f2715ae002c0098085002e12f44c140178002003c0088a471f822462009c001001e004452386b5000d003e00080090fd6003422880131232003c4c181ab09da3fdc43a80170016006c00086b71231005e22884e707be04642b7848f0852035c08b8e6f081619fc31d401380022b5c00080090fd6003422889ea801f000400487eb01d22b6a004c003000224640078001002600244c140138002246452380130022057c0058599002e06ac6ce80071a7204fc01040138002291c48c801f1306004c1ae800a80432aa41c18a948027000407c80130c62007e00080199232002400740178886111400580159b3a001a009c001148e246400980110232002c56f800906ba260a009c00101f2291c009800b09ce18a464a8e3b000e166472788748027000448c815f148d00460008ad0801b000456d40098002000c002891906d20022005c001159100261c28001154e001455440078002000c01680051581000e0008adb0002001c0018add0baa09b47d282770062170c004400780060db400340038002000c005801080070004006800b15ba007c00184bf1d62004c67a800680270cac11687b4801b00040058add0baa1d0c006801f098612d415c803502d63e945ec85df02c6005c00980ca80232b742ea8e4d0031002e0068011033a) (q (ReplayFast.packedGroup 2 0x2c56f800112320e0c48a400b800200243f58017001a00544c181df0b2a2b5c00e800b0026005c000800d00121fac00a8fd5130500560008875001e00445238919002a101400540158002291c48c8875001e00443ac863f0d2a037c00683370029005e00080090fd6005c0f28002802f000c0008a950012) (ReplayFast.packedGroup 1 0x38003000a000401640078002001c00c8982800f00040078011148e24640d5800b00121fac0068459000e1fd4062400b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22294 : (runProg 6 (evenMask 217) (s22294,get4 s22294 0) p22294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6279 := (m.poolC false [15, 53] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h30 h56 h62 h64 h78 h87 h92 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u61 := (R u64 (R u62 (R u30 Z3162 30) 62) 64)
  have u58 := (R u64 (R u62 (R u30 Z3171 30) 62) 64)
  have u54 := (R u64 (R u62 (R u30 Z3173 30) 62) 64)
  have u46 := (R u64 (R u62 (R u30 Z3174 30) 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s22294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4904 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5459 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1982,(R Z6456 u92 92),Z1982,Z1982⟩,Z3321⟩,⟨⟨Z181,(R Z5046 u63 63),Z181,Z181⟩,⟨(R Z1091 u87 87),(R (R Z5616 u32 32) u63 63),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2213 43),(R Z6872 u58 58),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3653⟩,⟨⟨Z359,(R (R Z5137 u63 63) u78 78),Z359,Z359⟩,⟨Z1287,Z5956,Z1287,Z1287⟩,⟨(R Z2485 u128 128),Z7227,(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z4330 u32 32)⟩,⟨⟨(R u107 Z554 107),(R (R Z5272 u32 32) u48 48),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u95 Z1610 95),Z6222,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u113 Z2725 113),(R Z7682 u54 54),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R (R Z4763 u48 48) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4927 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R (R Z5502 u48 48) u63 63),Z933,Z933⟩,⟨Z2028,(R Z6558 u92 92),Z2028,Z2028⟩,Z3399⟩,⟨⟨(R u65 Z226 65),(R (R Z5074 u78 78) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,(R Z5709 u32 32),Z1127,Z1127⟩,⟨(R u107 Z2238 107),(R Z6936 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3715⟩,⟨⟨Z386,(R (R Z5162 u60 60) u78 78),Z386,Z386⟩,⟨Z1343,(R Z6016 u54 54),Z1343,Z1343⟩,⟨(R u113 Z2515 113),(R Z7332 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z4458 u60 60)⟩,⟨⟨(R Z614 u92 92),(R (R Z5330 u32 32) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1742,(R (R Z6279 u16 16) u54 54),Z1742,Z1742⟩,(R (R Z2835 u87 87) u120 120),(R Z4794 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4965 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,(R (R Z5544 u32 32) u87 87),Z991,Z991⟩,⟨Z2062,Z6719,Z2062,Z2062⟩,Z3467⟩,⟨⟨Z283,(R Z5093 u78 78),Z283,Z283⟩,⟨Z1155,(R (R Z5758 u32 32) u60 60),Z1155,Z1155⟩,⟨(R u107 Z2277 107),Z7050,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3998⟩,⟨⟨Z405,(R Z5194 u87 87),Z405,Z405⟩,⟨Z1415,(R Z6064 u92 92),Z1415,Z1415⟩,⟨(R u113 Z2557 113),(R Z7430 u54 54),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4568 u32 32)⟩,⟨⟨Z724,(R Z5363 u32 32),Z724,Z724⟩,⟨Z1850,Z6338,Z1850,Z1850⟩,Z2986,(R (R Z4825 u63 63) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5002 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1027,(R (R Z5576 u63 63) u87 87),Z1027,Z1027⟩,⟨(R Z2100 u120 120),(R Z6789 u54 54),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3546⟩,⟨⟨Z323,(R (R (R Z5114 u63 63) u78 78) u87 87),Z323,Z323⟩,⟨Z1238,Z5789,Z1238,Z1238⟩,⟨(R u109 Z2326 109),(R Z7114 u54 54),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z4150 u32 32) u78 78)⟩,⟨⟨Z499,Z5236,Z499,Z499⟩,⟨(R u30 Z1525 30),(R Z6132 u92 92),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u116 Z2669 116),(R Z7525 u92 92),(R u116 Z2669 116),(R u116 Z2669 116)⟩,(R Z4737 u87 87)⟩,⟨⟨Z813,(R Z5418 u87 87),Z813,Z813⟩,⟨(R u109 Z1924 109),(R Z6396 u58 58),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u107 Z3044 107),(R Z4858 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4908 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z905,(R Z5466 u32 32),Z905,Z905⟩,⟨Z1990,(R Z6480 u54 54),Z1990,Z1990⟩,Z3352⟩,⟨⟨Z188,(R Z5058 u78 78),Z188,Z188⟩,⟨(R u30 Z1097 30),(R Z5653 u32 32),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u43 Z2225 43),Z6888,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3671⟩,⟨⟨Z366,(R (R Z5143 u48 48) u78 78),Z366,Z366⟩,⟨Z1305,(R Z5968 u16 16),Z1305,Z1305⟩,⟨(R u49 Z2495 49),(R Z7246 u58 58),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R Z4382 u32 32) u87 87)⟩,⟨⟨Z565,(R Z5297 u63 63),Z565,Z565⟩,⟨(R u95 (R Z1619 u87 87) 95),(R Z6238 u16 16),(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,⟨Z2779,(R Z7827 u54 54),Z2779,Z2779⟩,Z4769⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4938 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z957,(R (R Z5511 u32 32) u87 87),Z957,Z957⟩,⟨Z2044,(R Z6638 u54 54),Z2044,Z2044⟩,Z3433⟩,⟨⟨(R u65 Z233 65),(R (R Z5078 u32 32) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,(R (R Z5714 u32 32) u60 60),Z1134,Z1134⟩,⟨Z2242,(R Z6961 u92 92),Z2242,Z2242⟩,Z3756⟩,⟨⟨Z390,(R (R Z5169 u60 60) u78 78),Z390,Z390⟩,⟨(R (R Z1356 u92 92) u94 94),Z6034,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u113 Z2519 113),(R (R (R Z7358 u16 16) u54 54) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4528⟩,⟨⟨Z618,(R (R Z5339 u63 63) u87 87),Z618,Z618⟩,⟨Z1778,(R (R Z6286 u16 16) u58 58),Z1778,Z1778⟩,(R Z2839 u87 87),Z4800⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4970 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R (R (R Z5550 u32 32) u63 63) u87 87),Z997,Z997⟩,⟨Z2077,Z6736,Z2077,Z2077⟩,Z3495⟩,⟨⟨Z292,(R (R Z5097 u48 48) u78 78),Z292,Z292⟩,⟨Z1164,(R (R Z5765 u32 32) u60 60),Z1164,Z1164⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7058 u16 16) u92 92),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,(R Z4048 u63 63)⟩,⟨⟨(R u65 Z440 65),(R Z5205 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1434 u32 32),Z6092,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7447 u92 92),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,(R (R Z4586 u32 32) u63 63)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5372 u63 63),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1863 u52 52),Z6354,(R Z1863 u52 52),(R Z1863 u52 52)⟩,(R Z2993 u126 126),(R Z4835 u60 60)⟩⟩,⟨⟨⟨Z158,(R Z5011 u63 63),Z158,Z158⟩,⟨(R Z1036 u92 92),(R Z5598 u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6802 u54 54),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3557⟩,⟨⟨Z335,(R Z5118 u78 78),Z335,Z335⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5806 u63 63),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u109 Z2360 109),(R Z7159 u54 54),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z4166 u78 78)⟩,⟨⟨(R Z507 u78 78),Z5247,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u62 (R u30 Z1529 30) 62),Z6160,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R (R u116 Z2676 116) u120 120),Z7554,(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩,(R Z4750 u63 63)⟩,⟨⟨Z823,(R (R Z5430 u63 63) u87 87),Z823,Z823⟩,⟨Z1943,(R Z6410 u92 92),Z1943,Z1943⟩,(R u109 Z3143 109),(R Z4862 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4915 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R (R Z5472 u32 32) u63 63),Z921,Z921⟩,⟨Z1994,(R Z6488 u58 58),Z1994,Z1994⟩,Z3373⟩,⟨⟨Z192,(R Z5062 u78 78),Z192,Z192⟩,⟨(R u30 Z1103 30),(R Z5662 u63 63),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u107 Z2229 107),Z6898,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3682⟩,⟨⟨(R Z378 u16 16),(R (R Z5149 u32 32) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1312 30),Z5982,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u113 Z2507 113),(R Z7296 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z4404 u48 48) u87 87)⟩,⟨⟨(R Z588 u16 16),(R (R Z5306 u48 48) u63 63),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u95 (R Z1624 u87 87) 95),(R Z6246 u16 16),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,(R (R Z2784 u120 120) u126 126),Z4777⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4943,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R Z5521 u87 87),Z970,Z970⟩,⟨Z2049,(R Z6690 u54 54),Z2049,Z2049⟩,Z3451⟩,⟨⟨Z247,(R Z5082 u78 78),Z247,Z247⟩,⟨(R Z1143 u94 94),(R Z5729 u60 60),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z2269 107),(R Z6978 u54 54),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3830⟩,⟨⟨Z394,(R (R Z5175 u60 60) u78 78),Z394,Z394⟩,⟨(R Z1385 u31 31),Z6044,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7398,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,(R Z4552 u63 63)⟩,⟨⟨(R u109 Z657 109),Z5343,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1782,Z6300,Z1782,Z1782⟩,(R u56 (R (R Z2863 u52 52) u54 54) 56),(R Z4810 u60 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4980,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,(R (R Z5558 u63 63) u87 87),Z1006,Z1006⟩,⟨Z2084,(R Z6760 u54 54),Z2084,Z2084⟩,Z3510⟩,⟨⟨(R Z297 u78 78),(R (R Z5103 u78 78) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1201,(R (R Z5771 u32 32) u60 60),Z1201,Z1201⟩,⟨(R u109 Z2317 109),Z7071,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z4120 u63 63)⟩,⟨⟨Z459,(R Z5212 u32 32),Z459,Z459⟩,⟨(R (R Z1439 u32 32) u60 60),Z6112,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u113 Z2613 113),(R (R Z7484 u54 54) u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4648 u63 63)⟩,⟨⟨(R u95 Z758 95),(R (R Z5381 u32 32) u63 63),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨Z1876,(R Z6364 u92 92),Z1876,Z1876⟩,Z2999,Z4841⟩⟩,⟨⟨⟨Z162,(R Z5015 u32 32),Z162,Z162⟩,⟨Z1065,(R Z5603 u48 48),Z1065,Z1065⟩,⟨(R (R Z2176 u46 46) u58 58),Z6823,(R (R Z2176 u46 46) u58 58),(R (R Z2176 u46 46) u58 58)⟩,Z3582⟩,⟨⟨(R Z349 u87 87),(R Z5127 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1253 u120 120),(R (R Z5831 u48 48) u63 63),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7177 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z4180 u60 60) u78 78)⟩,⟨⟨Z512,Z5262,Z512,Z512⟩,⟨(R u62 (R u30 Z1539 30) 62),Z6186,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u49 Z2694 49),(R Z7576 u58 58),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R (R Z4754 u78 78) u87 87)⟩,⟨⟨(R Z827 u78 78),(R Z5442 u63 63),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1967 u46 46) u54 54),(R Z6434 u54 54),(R (R Z1967 u46 46) u54 54),(R (R Z1967 u46 46) u54 54)⟩,(R u109 Z3151 109),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4921,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z5487 u63 63),Z926,Z926⟩,⟨Z2020,Z6522,Z2020,Z2020⟩,Z3392⟩,⟨⟨(R u1 Z200 1),(R (R Z5068 u48 48) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1112 30),(R Z5684 u60 60),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z2234 107),Z6932,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3707⟩,⟨⟨Z382,(R (R (R Z5154 u32 32) u60 60) u78 78),Z382,Z382⟩,⟨Z1321,(R Z5992 u92 92),Z1321,Z1321⟩,⟨(R u113 Z2511 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4426⟩,⟨⟨Z593,(R Z5326 u63 63),Z593,Z593⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6266 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u56 Z2797 56),Z4786⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4951 u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z985 u87 87),(R Z5536 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u56 Z2055 56),Z6713,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3460⟩,⟨⟨Z268,(R (R Z5088 u78 78) u87 87),Z268,Z268⟩,⟨Z1149,(R (R Z5744 u48 48) u60 60),Z1149,Z1149⟩,⟨(R u107 Z2273 107),(R Z7023 u54 54),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3868⟩,⟨⟨Z398,(R (R Z5182 u63 63) u78 78),Z398,Z398⟩,⟨(R u95 Z1399 95),Z6054,(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u113 Z2553 113),Z7411,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4560 u32 32)⟩,⟨⟨(R u109 Z664 109),Z5352,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1827 107),(R Z6312 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2934 113),(R Z4818 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4991,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1019 116),(R (R Z5569 u60 60) u87 87),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2093,(R Z6773 u16 16),Z2093,Z2093⟩,Z3524⟩,⟨⟨Z308,(R (R Z5108 u78 78) u87 87),Z308,Z308⟩,⟨(R u56 Z1211 56),(R (R Z5778 u32 32) u63 63),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2322 109),Z7092,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z4138 u78 78)⟩,⟨⟨Z478,(R Z5227 u87 87),Z478,Z478⟩,⟨(R u95 Z1504 95),Z6122,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u116 Z2662 116),Z7506,(R u116 Z2662 116),(R u116 Z2662 116)⟩,(R (R Z4728 u60 60) u63 63)⟩,⟨⟨Z809,(R Z5396 u63 63),Z809,Z809⟩,⟨Z1885,(R Z6388 u54 54),Z1885,Z1885⟩,(R u107 Z3035 107),(R Z4849 u32 32)⟩⟩,⟨⟨⟨Z174,Z5021,Z174,Z174⟩,⟨Z1078,(R Z5609 u32 32),Z1078,Z1078⟩,⟨Z2202,(R (R Z6844 u54 54) u92 92),Z2202,Z2202⟩,Z3602⟩,⟨⟨Z353,(R Z5131 u78 78),Z353,Z353⟩,⟨Z1276,(R (R Z5856 u48 48) u63 63),Z1276,Z1276⟩,⟨Z2479,(R Z7192 u92 92),Z2479,Z2479⟩,(R Z4214 u32 32)⟩,⟨⟨(R u107 Z542 107),(R Z5268 u32 32),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u95 Z1602 95),(R Z6196 u92 92),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u113 Z2714 113),Z7637,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4758 u32 32) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5454 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1973,(R Z6442 u58 58),Z1973,Z1973⟩,(R u95 Z3255 95),(R Z4886 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4905 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5461 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1985,Z6466,Z1985,Z1985⟩,Z3322⟩,⟨⟨Z184,(R (R Z5050 u48 48) u63 63),Z184,Z184⟩,⟨Z1093,(R Z5629 u60 60),Z1093,Z1093⟩,⟨(R u43 Z2214 43),(R (R Z6879 u54 54) u58 58),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3654⟩,⟨⟨Z360,(R (R Z5138 u32 32) u78 78),Z360,Z360⟩,⟨Z1301,Z5960,Z1301,Z1301⟩,⟨(R Z2486 u128 128),(R Z7228 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z4332 u32 32)⟩,⟨⟨(R u107 Z557 107),(R (R Z5274 u32 32) u60 60),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u95 Z1611 95),(R Z6226 u58 58),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u113 Z2726 113),(R (R Z7683 u54 54) u58 58),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4765 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4928,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R Z5507 u60 60) u63 63),Z934,Z934⟩,⟨Z2032,(R Z6560 u92 92),Z2032,Z2032⟩,Z3413⟩,⟨⟨(R u65 Z227 65),(R Z5075 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,(R Z5710 u32 32),Z1128,Z1128⟩,⟨(R u107 Z2239 107),(R Z6942 u54 54),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3719⟩,⟨⟨Z387,(R (R Z5164 u63 63) u78 78),Z387,Z387⟩,⟨Z1353,Z6018,Z1353,Z1353⟩,⟨(R u113 Z2516 113),(R (R Z7339 u16 16) u54 54),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z4476 u32 32)⟩,⟨⟨(R Z615 u92 92),(R Z5331 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1768,(R (R Z6280 u16 16) u54 54),Z1768,Z1768⟩,(R (R Z2836 u87 87) u120 120),(R Z4796 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4967 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,(R (R Z5545 u32 32) u87 87),Z992,Z992⟩,⟨(R u56 Z2065 56),Z6725,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3488⟩,⟨⟨Z285,(R Z5094 u78 78),Z285,Z285⟩,⟨Z1158,(R (R Z5760 u32 32) u63 63),Z1158,Z1158⟩,⟨(R u107 Z2278 107),(R Z7054 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z4004⟩,⟨⟨(R u1 Z414 1),Z5195,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1416,Z6076,Z1416,Z1416⟩,⟨(R u113 Z2558 113),(R Z7434 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4570 u32 32) u48 48)⟩,⟨⟨(R Z746 u16 16),Z5365,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1858 u52 52),Z6340,(R Z1858 u52 52),(R Z1858 u52 52)⟩,Z2987,Z4827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1028 116),(R (R (R Z5580 u48 48) u63 63) u87 87),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z2101 u120 120),Z6794,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3547⟩,⟨⟨Z328,(R Z5115 u78 78),Z328,Z328⟩,⟨Z1239,(R Z5791 u48 48),Z1239,Z1239⟩,⟨(R u109 Z2328 109),Z7125,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z4152 u32 32) u78 78)⟩,⟨⟨Z501,(R Z5237 u32 32),Z501,Z501⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z6154 u54 54),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u116 Z2670 116),(R (R Z7527 u54 54) u92 92),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z4739⟩,⟨⟨Z820,(R Z5419 u87 87),Z820,Z820⟩,⟨(R u109 Z1930 109),Z6402,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z3047,(R Z4859 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4909 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R Z5467 u32 32),Z906,Z906⟩,⟨Z1991,Z6482,Z1991,Z1991⟩,Z3353⟩,⟨⟨Z189,(R (R Z5059 u78 78) u87 87),Z189,Z189⟩,⟨Z1098,Z5655,Z1098,Z1098⟩,⟨(R u107 Z2226 107),Z6889,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3672⟩,⟨⟨Z369,(R (R Z5145 u60 60) u78 78),Z369,Z369⟩,⟨Z1306,Z5972,Z1306,Z1306⟩,⟨(R u49 Z2496 49),Z7272,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z4398 u87 87)⟩,⟨⟨Z579,(R Z5300 u60 60),Z579,Z579⟩,⟨(R u95 (R Z1620 u87 87) 95),(R Z6240 u16 16),(R u95 (R Z1620 u87 87) 95),(R u95 (R Z1620 u87 87) 95)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7837 u54 54),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z4773⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4939,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5513 u87 87),Z958,Z958⟩,⟨Z2046,(R Z6640 u54 54),Z2046,Z2046⟩,Z3434⟩,⟨⟨(R u65 Z237 65),(R Z5079 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1137,Z5719,Z1137,Z1137⟩,⟨(R u43 Z2244 43),(R Z6967 u54 54),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3823⟩,⟨⟨Z391,(R (R Z5171 u63 63) u78 78),Z391,Z391⟩,⟨(R (R Z1359 u92 92) u94 94),Z6036,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u113 Z2520 113),(R (R (R Z7360 u16 16) u58 58) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z4534 u48 48)⟩,⟨⟨(R u45 Z622 45),Z5340,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1779,Z6294,Z1779,Z1779⟩,(R u64 (R u56 Z2848 56) 64),Z4801⟩⟩,⟨⟨⟨Z88,(R Z4971 u87 87),Z88,Z88⟩,⟨Z1000,(R Z5553 u87 87),Z1000,Z1000⟩,⟨Z2079,Z6742,Z2079,Z2079⟩,Z3498⟩,⟨⟨(R Z294 u78 78),(R (R Z5099 u60 60) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1167,(R (R Z5767 u32 32) u63 63),Z1167,Z1167⟩,⟨(R u109 Z2314 109),(R (R Z7064 u16 16) u54 54),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z4052 u78 78)⟩,⟨⟨(R u65 Z443 65),(R Z5207 u63 63),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z6094 u58 58),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z7449 u54 54) u92 92),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,(R (R Z4588 u32 32) u63 63)⟩,⟨⟨Z752,(R Z5375 u32 32),Z752,Z752⟩,⟨(R u116 Z1869 116),Z6356,(R u116 Z1869 116),(R u116 Z1869 116)⟩,(R Z2994 u126 126),(R Z4837 u63 63)⟩⟩,⟨⟨⟨Z159,(R Z5012 u32 32),Z159,Z159⟩,⟨Z1042,Z5599,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6812,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3560⟩,⟨⟨Z341,(R (R Z5122 u48 48) u78 78),Z341,Z341⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5810 u48 48) u63 63),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7160,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z4168 u78 78)⟩,⟨⟨(R Z508 u78 78),Z5250,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1536 30),(R Z6170 u16 16),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R (R u116 Z2677 116) u120 120),(R Z7561 u54 54),(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩,(R Z4751 u78 78)⟩,⟨⟨(R Z824 u78 78),(R Z5433 u32 32),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1950,(R Z6412 u92 92),Z1950,Z1950⟩,(R u109 Z3145 109),(R (R Z4865 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4916 u48 48) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R Z5478 u60 60),Z922,Z922⟩,⟨Z1995,(R Z6494 u92 92),Z1995,Z1995⟩,Z3375⟩,⟨⟨Z193,(R (R Z5063 u32 32) u78 78),Z193,Z193⟩,⟨(R u30 Z1106 30),(R (R Z5667 u32 32) u48 48),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u107 Z2230 107),Z6911,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3683⟩,⟨⟨(R Z379 u16 16),(R (R Z5150 u32 32) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 Z1313 30),Z5984,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u113 Z2508 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z4418 u63 63) u87 87)⟩,⟨⟨(R Z590 u16 16),(R (R Z5311 u60 60) u63 63),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u95 Z1659 95),(R Z6248 u16 16),(R u95 Z1659 95),(R u95 Z1659 95)⟩,(R Z2785 u126 126),(R Z4781 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4944,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R Z5529 u60 60) u87 87),Z971,Z971⟩,⟨Z2050,(R Z6692 u54 54),Z2050,Z2050⟩,Z3452⟩,⟨⟨Z261,(R (R Z5083 u48 48) u78 78),Z261,Z261⟩,⟨(R Z1145 u94 94),(R Z5733 u48 48),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6980 u58 58),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3854⟩,⟨⟨Z395,(R (R Z5177 u63 63) u78 78),Z395,Z395⟩,⟨(R Z1386 u31 31),Z6046,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7401 u92 92),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,(R Z4554 u32 32)⟩,⟨⟨(R u109 Z659 109),Z5344,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1784,Z6302,Z1784,Z1784⟩,(R u113 Z2921 113),(R Z4812 u63 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4981 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1014 u52 52),(R Z5559 u87 87),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2086,Z6761,Z2086,Z2086⟩,Z3517⟩,⟨⟨(R Z298 u78 78),(R (R Z5104 u78 78) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1204,(R (R Z5773 u32 32) u63 63),Z1204,Z1204⟩,⟨(R u109 Z2318 109),(R Z7078 u54 54),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z4124 u78 78)⟩,⟨⟨Z471,(R Z5221 u63 63),Z471,Z471⟩,⟨Z1466,Z6116,Z1466,Z1466⟩,⟨(R u113 Z2614 113),Z7489,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4672 u63 63)⟩,⟨⟨(R u95 Z767 95),(R Z5387 u60 60),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u116 Z1879 116),Z6374,(R u116 Z1879 116),(R u116 Z1879 116)⟩,(R u107 Z3028 107),Z4842⟩⟩,⟨⟨⟨Z164,(R (R Z5016 u32 32) u48 48),Z164,Z164⟩,⟨Z1067,(R Z5605 u60 60),Z1067,Z1067⟩,⟨(R Z2177 u46 46),(R Z6825 u54 54),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3585⟩,⟨⟨(R Z350 u87 87),(R (R Z5128 u32 32) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1254,(R (R Z5836 u60 60) u63 63),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7178 u16 16) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z4188 u63 63) u78 78)⟩,⟨⟨(R u43 Z519 43),(R Z5263 u48 48),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u30 Z1540 30) u32 32),Z6188,(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,⟨(R u113 Z2708 113),(R (R Z7593 u54 54) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4755 u78 78)⟩,⟨⟨(R Z829 u78 78),Z5443,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1969 u46 46) u54 54),(R Z6436 u54 54),(R (R Z1969 u46 46) u54 54),(R (R Z1969 u46 46) u54 54)⟩,(R Z3153 u126 126),(R Z4875 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4923 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,(R Z5491 u60 60),Z927,Z927⟩,⟨Z2021,(R Z6542 u92 92),Z2021,Z2021⟩,Z3393⟩,⟨⟨(R u1 Z206 1),(R (R Z5070 u60 60) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1122,(R Z5697 u63 63),Z1122,Z1122⟩,⟨(R u107 Z2235 107),Z6933,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3708⟩,⟨⟨Z383,(R (R (R Z5156 u32 32) u63 63) u78 78),Z383,Z383⟩,⟨(R u30 Z1324 30),Z6006,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u113 Z2512 113),(R (R Z7316 u16 16) u54 54),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z4430 u32 32)⟩,⟨⟨Z602,(R Z5327 u87 87),Z602,Z602⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6270 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2827,Z4788⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4953,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z988 u87 87),(R (R Z5537 u48 48) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2056,(R Z6715 u16 16),Z2056,Z2056⟩,Z3462⟩,⟨⟨Z270,(R Z5090 u78 78),Z270,Z270⟩,⟨Z1151,(R (R Z5746 u48 48) u63 63),Z1151,Z1151⟩,⟨(R u107 Z2274 107),(R Z7031 u54 54),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3875⟩,⟨⟨Z399,(R (R (R Z5184 u48 48) u60 60) u78 78),Z399,Z399⟩,⟨(R u95 Z1403 95),Z6056,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u113 Z2554 113),(R Z7413 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4562 u32 32)⟩,⟨⟨(R Z665 u78 78),(R Z5353 u32 32),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1828 107),Z6328,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2942,(R Z4819 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4994,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1021,(R (R Z5571 u63 63) u87 87),Z1021,Z1021⟩,⟨(R Z2096 u120 120),Z6780,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3540⟩,⟨⟨Z309,(R (R Z5109 u78 78) u87 87),Z309,Z309⟩,⟨(R u56 Z1217 56),(R (R (R Z5780 u32 32) u48 48) u60 60),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2323 109),Z7095,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z4140 u78 78)⟩,⟨⟨Z480,(R Z5228 u87 87),Z480,Z480⟩,⟨(R u95 Z1506 95),Z6124,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u116 Z2663 116),(R Z7508 u54 54),(R u116 Z2663 116),(R u116 Z2663 116)⟩,(R Z4733 u78 78)⟩,⟨⟨Z810,(R Z5402 u63 63),Z810,Z810⟩,⟨Z1890,Z6390,Z1890,Z1890⟩,(R u107 Z3037 107),Z4852⟩⟩,⟨⟨⟨Z175,(R Z5028 u63 63),Z175,Z175⟩,⟨Z1088,(R Z5611 u32 32),Z1088,Z1088⟩,⟨Z2203,Z6866,Z2203,Z2203⟩,Z3603⟩,⟨⟨Z354,(R Z5132 u78 78),Z354,Z354⟩,⟨Z1278,(R (R Z5861 u60 60) u63 63),Z1278,Z1278⟩,⟨(R Z2482 u128 128),Z7199,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z4216 u32 32)⟩,⟨⟨(R u107 Z545 107),(R Z5269 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u95 Z1604 95),Z6210,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u113 Z2718 113),(R Z7646 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4760 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5455,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1975,Z6450,Z1975,Z1975⟩,(R Z3258 u128 128),(R Z4893 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4906 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,(R Z5464 u32 32),Z883,Z883⟩,⟨Z1988,Z6468,Z1988,Z1988⟩,Z3326⟩,⟨⟨Z185,(R (R Z5055 u60 60) u63 63),Z185,Z185⟩,⟨(R Z1094 u87 87),(R (R Z5646 u48 48) u63 63),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z2216 43),(R Z6885 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3656⟩,⟨⟨Z363,(R Z5139 u78 78),Z363,Z363⟩,⟨Z1302,Z5962,Z1302,Z1302⟩,⟨(R u49 Z2490 49),(R Z7234 u54 54),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z4370 u87 87)⟩,⟨⟨(R u107 Z558 107),(R (R Z5276 u32 32) u63 63),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u95 Z1614 95),(R Z6234 u16 16),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨Z2731,(R Z7691 u92 92),Z2731,Z2731⟩,(R (R Z4767 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4930,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z5509 u87 87),Z936,Z936⟩,⟨Z2041,(R (R Z6562 u58 58) u92 92),Z2041,Z2041⟩,Z3418⟩,⟨⟨(R u65 Z231 65),(R Z5076 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1131,(R Z5711 u32 32),Z1131,Z1131⟩,⟨(R u107 Z2240 107),Z6956,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3733⟩,⟨⟨Z388,(R Z5166 u78 78),Z388,Z388⟩,⟨(R (R Z1354 u92 92) u94 94),Z6020,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u113 Z2517 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z4512 u63 63)⟩,⟨⟨(R Z616 u92 92),(R Z5333 u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1774,(R Z6282 u16 16),Z1774,Z1774⟩,(R (R Z2837 u87 87) u120 120),(R Z4798 u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4968 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z994,(R (R (R Z5546 u32 32) u48 48) u87 87),Z994,Z994⟩,⟨(R u56 Z2068 56),Z6728,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3489⟩,⟨⟨Z286,(R Z5095 u78 78),Z286,Z286⟩,⟨Z1160,(R Z5762 u32 32),Z1160,Z1160⟩,⟨(R u45 Z2306 45),(R Z7056 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z4010 u32 32)⟩,⟨⟨(R u65 Z434 65),Z5197,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,(R Z6086 u54 54),Z1421,Z1421⟩,⟨Z2575,Z7437,Z2575,Z2575⟩,(R (R Z4572 u32 32) u48 48)⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z5367,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1861 u52 52),Z6350,(R Z1861 u52 52),(R Z1861 u52 52)⟩,Z2988,(R Z4828 u32 32)⟩⟩,⟨⟨⟨Z139,(R Z5007 u48 48),Z139,Z139⟩,⟨(R u116 Z1031 116),(R (R (R Z5585 u60 60) u63 63) u87 87),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3553⟩,⟨⟨Z330,(R Z5116 u78 78),Z330,Z330⟩,⟨Z1241,(R Z5797 u48 48),Z1241,Z1241⟩,⟨(R u109 Z2356 109),(R Z7134 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z4160 u78 78)⟩,⟨⟨Z505,(R Z5244 u60 60),Z505,Z505⟩,⟨(R u30 Z1527 30),(R Z6156 u54 54),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u116 Z2674 116),(R (R Z7529 u58 58) u92 92),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4740⟩,⟨⟨Z821,(R Z5420 u87 87),Z821,Z821⟩,⟨(R u109 Z1931 109),Z6404,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u116 Z3092 116),(R Z4860 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4910 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R (R Z5468 u32 32) u48 48),Z907,Z907⟩,⟨Z1992,Z6484,Z1992,Z1992⟩,Z3357⟩,⟨⟨Z190,(R Z5060 u78 78),Z190,Z190⟩,⟨(R u30 Z1100 30),(R Z5658 u48 48),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u107 Z2227 107),Z6895,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3675⟩,⟨⟨Z372,(R (R Z5147 u63 63) u78 78),Z372,Z372⟩,⟨Z1307,Z5974,Z1307,Z1307⟩,⟨(R u49 Z2499 49),(R Z7274 u54 54),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z4400 u87 87)⟩,⟨⟨(R Z586 u16 16),(R Z5302 u63 63),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u95 (R Z1622 u87 87) 95),(R Z6242 u16 16),(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,(R (R Z2782 u120 120) u126 126),(R Z4774 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4940,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,(R (R Z5518 u60 60) u87 87),Z959,Z959⟩,⟨Z2047,(R Z6658 u54 54),Z2047,Z2047⟩,Z3436⟩,⟨⟨(R u65 Z239 65),(R Z5080 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,(R Z5720 u48 48),Z1140,Z1140⟩,⟨(R u43 Z2246 43),(R Z6969 u58 58),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3828⟩,⟨⟨Z392,(R Z5172 u78 78),Z392,Z392⟩,⟨Z1360,(R Z6038 u16 16),Z1360,Z1360⟩,⟨(R u113 Z2521 113),(R (R Z7379 u16 16) u54 54),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z4536 u48 48)⟩,⟨⟨(R u45 Z628 45),Z5341,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1780,Z6296,Z1780,Z1780⟩,(R u64 (R u56 Z2849 56) 64),Z4802⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4972 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,(R (R Z5554 u48 48) u87 87),Z1001,Z1001⟩,⟨Z2080,Z6757,Z2080,Z2080⟩,Z3500⟩,⟨⟨(R Z295 u78 78),(R (R Z5101 u63 63) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1169 u31 31),(R Z5768 u32 32),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u109 Z2315 109),(R (R Z7066 u16 16) u58 58),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z4082 u32 32)⟩,⟨⟨(R u65 Z449 65),Z5209,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1436 u32 32) u60 60),(R Z6096 u58 58),(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7475 u54 54),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,(R Z4620 u63 63)⟩,⟨⟨(R u95 Z753 95),(R (R Z5377 u32 32) u48 48),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u116 Z1873 116),Z6358,(R u116 Z1873 116),(R u116 Z1873 116)⟩,Z2996,Z4838⟩⟩,⟨⟨⟨Z160,(R Z5013 u32 32),Z160,Z160⟩,⟨Z1063,Z5600,Z1063,Z1063⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6814 u54 54),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3575⟩,⟨⟨(R Z347 u87 87),(R (R Z5124 u60 60) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5818 u48 48),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7167 u54 54),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z4170 u48 48) u78 78)⟩,⟨⟨(R Z510 u78 78),(R Z5257 u63 63),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z6174,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R (R u116 Z2679 116) u120 120),Z7572,(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩,(R Z4752 u78 78)⟩,⟨⟨(R Z825 u78 78),Z5434,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1956,Z6422,Z1956,Z1956⟩,(R u109 Z3147 109),(R (R Z4867 u32 32) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4918 u60 60) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,(R Z5480 u63 63),Z923,Z923⟩,⟨Z2017,(R Z6496 u92 92),Z2017,Z2017⟩,Z3378⟩,⟨⟨Z194,(R Z5066 u78 78),Z194,Z194⟩,⟨Z1107,(R (R Z5669 u32 32) u60 60),Z1107,Z1107⟩,⟨(R u107 Z2232 107),(R Z6920 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3684⟩,⟨⟨Z380,(R (R Z5151 u32 32) u78 78),Z380,Z380⟩,⟨(R u30 Z1318 30),Z5986,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u113 Z2509 113),(R (R Z7303 u16 16) u54 54),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z4420 u63 63) u87 87)⟩,⟨⟨(R Z591 u16 16),Z5316,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z6254 u16 16) u92 92),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,(R (R Z2786 u120 120) u126 126),(R Z4783 u63 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4945,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z983 u87 87),(R (R Z5531 u63 63) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u56 Z2052 56),(R (R Z6694 u54 54) u58 58),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3454⟩,⟨⟨Z262,(R (R Z5085 u60 60) u78 78),Z262,Z262⟩,⟨(R Z1146 u94 94),(R Z5738 u48 48),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2271 107),(R (R Z6997 u54 54) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3861⟩,⟨⟨Z396,(R (R Z5178 u48 48) u78 78),Z396,Z396⟩,⟨(R u95 Z1397 95),Z6050,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7405,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,(R Z4556 u32 32)⟩,⟨⟨(R u109 Z660 109),(R Z5347 u48 48),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1789 43),Z6304,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2924 113),(R Z4813 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4988 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R (R Z5565 u63 63) u87 87),Z1016,Z1016⟩,⟨Z2088,(R Z6767 u16 16),Z2088,Z2088⟩,Z3519⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5105 u32 32) u78 78) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1207,(R (R Z5774 u32 32) u48 48),Z1207,Z1207⟩,⟨(R u109 Z2320 109),Z7083,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z4126 u78 78)⟩,⟨⟨Z472,(R Z5224 u87 87),Z472,Z472⟩,⟨(R u30 Z1471 30),Z6118,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u113 Z2616 113),Z7501,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4692 u63 63)⟩,⟨⟨Z772,(R Z5389 u63 63),Z772,Z772⟩,⟨(R u116 Z1880 116),Z6378,(R u116 Z1880 116),(R u116 Z1880 116)⟩,(R u107 Z3031 107),(R Z4846 u60 60)⟩⟩,⟨⟨⟨Z165,(R (R Z5018 u32 32) u60 60),Z165,Z165⟩,⟨Z1076,(R Z5607 u63 63),Z1076,Z1076⟩,⟨(R (R Z2178 u46 46) u58 58),Z6833,(R (R Z2178 u46 46) u58 58),(R (R Z2178 u46 46) u58 58)⟩,Z3586⟩,⟨⟨(R Z351 u87 87),(R Z5129 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1255,(R Z5842 u63 63),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7186 u16 16) u58 58),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z4202⟩,⟨⟨(R u43 Z522 43),(R Z5265 u60 60),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u95 Z1599 95),Z6190,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u113 Z2712 113),(R (R Z7628 u54 54) u58 58),(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4756 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5446,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1970,Z6438,Z1970,Z1970⟩,(R u95 Z3250 95),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4925,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,(R Z5493 u63 63),Z931,Z931⟩,⟨Z2025,(R (R Z6554 u54 54) u92 92),Z2025,Z2025⟩,Z3394⟩,⟨⟨(R u65 Z221 65),(R (R Z5072 u63 63) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,(R (R Z5701 u48 48) u63 63),Z1124,Z1124⟩,⟨(R u107 Z2236 107),Z6934,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3710⟩,⟨⟨Z384,(R Z5159 u78 78),Z384,Z384⟩,⟨Z1341,Z6008,Z1341,Z1341⟩,⟨(R u113 Z2513 113),(R Z7320 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z4432 u32 32)⟩,⟨⟨(R Z612 u92 92),(R Z5328 u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6272 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2830,(R Z4789 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4955,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R (R Z5539 u60 60) u87 87),Z989,Z989⟩,⟨(R u56 Z2059 56),Z6716,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3463⟩,⟨⟨Z276,(R Z5091 u78 78),Z276,Z276⟩,⟨Z1152,(R (R Z5751 u60 60) u63 63),Z1152,Z1152⟩,⟨(R u107 Z2275 107),(R (R Z7032 u54 54) u58 58),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3881⟩,⟨⟨Z402,(R (R (R Z5186 u48 48) u63 63) u78 78),Z402,Z402⟩,⟨(R u95 Z1404 95),Z6058,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u113 Z2555 113),(R Z7419 u54 54),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4564 u32 32)⟩,⟨⟨(R u30 Z688 30),(R Z5360 u60 60),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1833,(R Z6334 u54 54),Z1833,Z1833⟩,Z2975,(R (R Z4821 u48 48) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4999 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1022 116),(R (R Z5572 u48 48) u87 87),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z2098 u120 120),Z6782,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3543⟩,⟨⟨Z310,(R (R (R Z5110 u48 48) u78 78) u87 87),Z310,Z310⟩,⟨(R u56 Z1220 56),(R (R (R Z5782 u32 32) u48 48) u63 63),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 Z2324 109),(R Z7103 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z4142 u78 78)⟩,⟨⟨Z488,(R (R Z5232 u60 60) u87 87),Z488,Z488⟩,⟨(R u95 Z1507 95),Z6126,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u116 Z2664 116),(R Z7512 u92 92),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z4734⟩,⟨⟨Z811,(R (R Z5411 u48 48) u63 63),Z811,Z811⟩,⟨(R u45 Z1892 45),Z6392,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3041 107),Z4853⟩⟩,⟨⟨⟨Z176,(R Z5035 u63 63),Z176,Z176⟩,⟨(R Z1089 u87 87),(R (R Z5612 u32 32) u48 48),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2204,(R Z6870 u54 54),Z2204,Z2204⟩,Z3620⟩,⟨⟨Z356,(R (R Z5133 u48 48) u78 78),Z356,Z356⟩,⟨Z1281,(R (R (R Z5867 u48 48) u60 60) u63 63),Z1281,Z1281⟩,⟨Z2483,(R Z7200 u58 58),Z2483,Z2483⟩,(R Z4252 u63 63)⟩,⟨⟨(R u107 Z547 107),(R Z5270 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u95 Z1605 95),(R Z6218 u54 54),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u113 Z2719 113),(R (R Z7648 u54 54) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4761 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5456,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1979,Z6452,Z1979,Z1979⟩,Z3318,(R (R Z4897 u48 48) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4907 u78 78) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,(R Z5465 u32 32),Z904,Z904⟩,⟨Z1989,(R Z6478 u54 54),Z1989,Z1989⟩,Z3339⟩,⟨⟨Z187,(R Z5057 u78 78),Z187,Z187⟩,⟨Z1095,(R (R Z5651 u60 60) u63 63),Z1095,Z1095⟩,⟨(R u43 Z2223 43),Z6886,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3660⟩,⟨⟨Z365,(R Z5142 u78 78),Z365,Z365⟩,⟨Z1304,(R Z5966 u16 16),Z1304,Z1304⟩,⟨(R u49 Z2491 49),(R Z7238 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z4380 u87 87)⟩,⟨⟨Z559,(R Z5295 u60 60),Z559,Z559⟩,⟨(R u95 Z1617 95),(R Z6236 u16 16),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨Z2770,(R Z7819 u54 54),Z2770,Z2770⟩,Z4768⟩⟩,⟨⟨⟨Z35,(R Z4936 u63 63),Z35,Z35⟩,⟨Z941,(R Z5510 u87 87),Z941,Z941⟩,⟨Z2043,(R (R Z6564 u58 58) u92 92),Z2043,Z2043⟩,Z3432⟩,⟨⟨(R u65 Z232 65),(R Z5077 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,(R (R Z5712 u32 32) u48 48),Z1133,Z1133⟩,⟨(R u107 Z2241 107),Z6959,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3735⟩,⟨⟨Z389,(R (R Z5167 u48 48) u78 78),Z389,Z389⟩,⟨(R (R Z1355 u92 92) u94 94),Z6032,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u113 Z2518 113),(R (R Z7351 u16 16) u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z4516 u32 32)⟩,⟨⟨(R Z617 u92 92),(R (R Z5337 u60 60) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1775,(R Z6284 u16 16),Z1775,Z1775⟩,(R (R Z2838 u87 87) u120 120),(R Z4799 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4969 u32 32) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z995,(R (R (R Z5548 u32 32) u60 60) u87 87),Z995,Z995⟩,⟨Z2076,(R Z6732 u16 16),Z2076,Z2076⟩,Z3493⟩,⟨⟨Z289,(R Z5096 u78 78),Z289,Z289⟩,⟨Z1161,(R (R Z5763 u32 32) u48 48),Z1161,Z1161⟩,⟨(R u45 Z2310 45),(R Z7057 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z4012 u32 32)⟩,⟨⟨(R u65 Z437 65),Z5199,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,(R Z6088 u54 54),Z1427,Z1427⟩,⟨(R u49 Z2588 49),(R Z7442 u58 58),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4580 u32 32) u60 60)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5368 u48 48),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1862 u52 52),Z6352,(R Z1862 u52 52),(R Z1862 u52 52)⟩,Z2992,Z4831⟩⟩,⟨⟨⟨Z141,(R Z5009 u60 60),Z141,Z141⟩,⟨(R u116 Z1034 116),Z5587,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6800,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3555⟩,⟨⟨Z333,(R (R Z5117 u32 32) u78 78),Z333,Z333⟩,⟨Z1244,(R Z5804 u60 60),Z1244,Z1244⟩,⟨(R u109 Z2357 109),Z7155,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z4164 u78 78)⟩,⟨⟨(R Z506 u78 78),(R Z5246 u63 63),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u62 (R u30 Z1528 30) 62),Z6158,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R (R u116 Z2675 116) u120 120),Z7549,(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩,(R Z4741 u32 32)⟩,⟨⟨Z822,(R (R Z5421 u32 32) u87 87),Z822,Z822⟩,⟨Z1939,Z6406,Z1939,Z1939⟩,(R (R Z3101 u92 92) u128 128),(R Z4861 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4911 u32 32) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,(R (R Z5470 u32 32) u60 60),Z920,Z920⟩,⟨Z1993,(R Z6486 u58 58),Z1993,Z1993⟩,Z3372⟩,⟨⟨Z191,(R Z5061 u78 78),Z191,Z191⟩,⟨Z1101,(R Z5660 u60 60),Z1101,Z1101⟩,⟨(R u107 Z2228 107),(R Z6897 u54 54),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3680⟩,⟨⟨(R Z377 u16 16),(R (R Z5148 u32 32) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1308 30),Z5978,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u113 Z2506 113),(R Z7279 u54 54),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z4402 u48 48) u87 87)⟩,⟨⟨(R Z587 u16 16),(R (R Z5304 u48 48) u60 60),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u95 (R Z1623 u87 87) 95),(R Z6244 u16 16),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,(R Z2783 u120 120),Z4776⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4941,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,(R (R Z5520 u63 63) u87 87),Z960,Z960⟩,⟨Z2048,Z6664,Z2048,Z2048⟩,Z3439⟩,⟨⟨Z244,(R Z5081 u78 78),Z244,Z244⟩,⟨(R Z1142 u94 94),Z5726,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u43 Z2251 43),Z6976,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3829⟩,⟨⟨Z393,(R (R Z5173 u48 48) u78 78),Z393,Z393⟩,⟨Z1362,Z6042,Z1362,Z1362⟩,⟨(R u49 Z2532 49),(R (R (R Z7393 u16 16) u54 54) u58 58),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4544 u60 60)⟩,⟨⟨(R u45 Z634 45),(R Z5342 u32 32),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1781,Z6298,Z1781,Z1781⟩,(R u64 (R u56 Z2860 56) 64),(R Z4803 u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4978 u63 63) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,(R (R Z5556 u60 60) u87 87),Z1003,Z1003⟩,⟨Z2082,Z6758,Z2082,Z2082⟩,Z3501⟩,⟨⟨Z296,(R (R Z5102 u78 78) u87 87),Z296,Z296⟩,⟨(R Z1173 u31 31),(R (R Z5769 u32 32) u48 48),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u109 Z2316 109),Z7069,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z4084 u32 32)⟩,⟨⟨Z455,Z5211,Z455,Z455⟩,⟨(R (R Z1438 u32 32) u60 60),Z6102,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7476,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,(R Z4640 u60 60)⟩,⟨⟨(R u95 Z756 95),(R (R Z5379 u32 32) u60 60),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u116 Z1875 116),(R Z6362 u92 92),(R u116 Z1875 116),(R u116 Z1875 116)⟩,(R Z2997 u126 126),(R Z4839 u32 32)⟩⟩,⟨⟨⟨Z161,(R Z5014 u32 32),Z161,Z161⟩,⟨Z1064,Z5601,Z1064,Z1064⟩,⟨Z2155,(R Z6819 u92 92),Z2155,Z2155⟩,Z3581⟩,⟨⟨Z348,(R (R Z5126 u63 63) u78 78),Z348,Z348⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5827 u63 63),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R Z4172 u48 48) u78 78)⟩,⟨⟨(R Z511 u78 78),Z5261,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u62 (R u30 Z1538 30) 62),Z6182,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R (R u116 Z2680 116) u120 120),(R Z7574 u54 54),(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩,(R Z4753 u78 78)⟩,⟨⟨(R Z826 u78 78),Z5436,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1964 u46 46) u54 54),Z6426,(R (R Z1964 u46 46) u54 54),(R (R Z1964 u46 46) u54 54)⟩,(R u109 Z3150 109),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4920 u63 63) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R Z5485 u60 60),Z924,Z924⟩,⟨Z2018,(R Z6518 u54 54),Z2018,Z2018⟩,Z3382⟩,⟨⟨(R u1 Z195 1),(R Z5067 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1109 30),(R (R Z5671 u32 32) u63 63),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u107 Z2233 107),(R (R Z6928 u16 16) u54 54),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3688⟩,⟨⟨Z381,(R (R (R Z5152 u32 32) u48 48) u78 78),Z381,Z381⟩,⟨(R u30 Z1319 30),(R Z5990 u92 92),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u113 Z2510 113),(R (R Z7305 u16 16) u58 58),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z4422⟩,⟨⟨Z592,(R Z5317 u32 32),Z592,Z592⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6256 u16 16) u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2787,(R Z4785 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4949 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u87 87),(R (R Z5532 u32 32) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2053,(R (R Z6696 u54 54) u58 58),Z2053,Z2053⟩,Z3458⟩,⟨⟨Z267,(R (R Z5087 u63 63) u78 78),Z267,Z267⟩,⟨(R Z1147 u94 94),(R Z5742 u63 63),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u107 Z2272 107),(R Z7018 u54 54),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3866⟩,⟨⟨Z397,(R (R Z5180 u60 60) u78 78),Z397,Z397⟩,⟨(R u95 Z1398 95),Z6052,(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7407 u54 54),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,(R Z4558 u32 32)⟩,⟨⟨(R u109 Z663 109),(R Z5351 u63 63),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1815 107),(R Z6310 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2928 113),(R (R Z4816 u32 32) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4990 u63 63),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,(R Z5566 u87 87),Z1018,Z1018⟩,⟨Z2090,(R (R Z6769 u16 16) u92 92),Z2090,Z2090⟩,Z3521⟩,⟨⟨Z300,(R (R Z5107 u78 78) u87 87),Z300,Z300⟩,⟨(R u56 Z1208 56),(R (R Z5776 u32 32) u60 60),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z2321 109),(R Z7091 u54 54),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z4128 u78 78)⟩,⟨⟨Z475,(R (R Z5225 u32 32) u87 87),Z475,Z475⟩,⟨(R u95 Z1503 95),Z6120,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u113 Z2617 113),(R Z7502 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4708 u48 48) u63 63)⟩,⟨⟨Z808,(R Z5394 u60 60),Z808,Z808⟩,⟨(R u116 Z1882 116),(R Z6386 u54 54),(R u116 Z1882 116),(R u116 Z1882 116)⟩,(R u107 Z3033 107),(R Z4848 u63 63)⟩⟩,⟨⟨⟨Z172,(R (R Z5020 u32 32) u63 63),Z172,Z172⟩,⟨Z1077,(R Z5608 u32 32),Z1077,Z1077⟩,⟨Z2201,(R Z6842 u92 92),Z2201,Z2201⟩,Z3598⟩,⟨⟨(R Z352 u87 87),(R Z5130 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1275,(R (R Z5846 u48 48) u63 63),Z1275,Z1275⟩,⟨Z2476,Z7191,Z2476,Z2476⟩,Z4212⟩,⟨⟨(R u43 Z531 43),(R Z5267 u63 63),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u95 Z1601 95),(R Z6194 u92 92),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u113 Z2713 113),(R Z7633 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4757 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5453 u63 63),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1972,Z6440,Z1972,Z1972⟩,(R u95 Z3252 95),(R Z4880 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4926,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R Z5498 u63 63),Z932,Z932⟩,⟨Z2026,(R (R Z6556 u54 54) u92 92),Z2026,Z2026⟩,Z3395⟩,⟨⟨(R u65 Z225 65),(R Z5073 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1125,(R Z5708 u32 32),Z1125,Z1125⟩,⟨(R u107 Z2237 107),Z6935,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3712⟩,⟨⟨Z385,(R (R Z5160 u48 48) u78 78),Z385,Z385⟩,⟨Z1342,(R Z6014 u54 54),Z1342,Z1342⟩,⟨(R u113 Z2514 113),(R (R Z7328 u16 16) u54 54),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z4450 u48 48)⟩,⟨⟨Z613,(R Z5329 u87 87),Z613,Z613⟩,⟨Z1731,(R (R Z6278 u16 16) u54 54),Z1731,Z1731⟩,(R Z2834 u120 120),Z4790⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4956 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R (R Z5541 u63 63) u87 87),Z990,Z990⟩,⟨(R u56 Z2061 56),Z6718,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3464⟩,⟨⟨Z277,(R (R Z5092 u32 32) u78 78),Z277,Z277⟩,⟨Z1154,(R (R Z5756 u32 32) u48 48),Z1154,Z1154⟩,⟨(R u107 Z2276 107),(R Z7037 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3980 u78 78)⟩,⟨⟨Z404,(R (R (R Z5191 u60 60) u63 63) u78 78),Z404,Z404⟩,⟨(R Z1410 u92 92),(R Z6062 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2556 113),Z7428,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4566 u32 32)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5362 u63 63),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1837,(R Z6336 u54 54),Z1837,Z1837⟩,Z2976,(R (R Z4823 u60 60) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5001 u63 63),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1025 116),(R (R Z5574 u60 60) u87 87),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z2099 u120 120),(R Z6783 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3545⟩,⟨⟨Z320,(R (R (R Z5112 u60 60) u78 78) u87 87),Z320,Z320⟩,⟨(R Z1222 u32 32),(R (R (R Z5787 u32 32) u60 60) u63 63),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 Z2325 109),Z7112,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z4144 u78 78)⟩,⟨⟨Z489,(R (R Z5234 u63 63) u87 87),Z489,Z489⟩,⟨(R Z1517 u94 94),(R Z6130 u92 92),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u116 Z2668 116),(R Z7518 u54 54),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z4735⟩,⟨⟨Z812,(R (R Z5416 u60 60) u63 63),Z812,Z812⟩,⟨(R u109 Z1918 109),(R Z6394 u58 58),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u107 Z3042 107),(R Z4854 u48 48)⟩⟩,⟨⟨⟨Z178,(R Z5044 u60 60),Z178,Z178⟩,⟨(R Z1090 u87 87),(R (R Z5614 u32 32) u60 60),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2205,Z6871,Z2205,Z2205⟩,Z3652⟩,⟨⟨Z357,(R (R Z5135 u60 60) u78 78),Z357,Z357⟩,⟨Z1286,Z5954,Z1286,Z1286⟩,⟨(R Z2484 u128 128),(R Z7223 u54 54),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z4276 u32 32)⟩,⟨⟨(R u107 Z548 107),(R Z5271 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u95 Z1608 95),(R Z6220 u54 54),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u113 Z2720 113),(R Z7674 u54 54),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4762 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5458,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1981,(R Z6454 u92 92),Z1981,Z1981⟩,Z3320,(R (R Z4902 u60 60) u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22294 ok22294)
