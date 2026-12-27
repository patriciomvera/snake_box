import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s21143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 79171279847440) (lf 57349) (lf 57349)) (node (lf 61026049810447) (lf 900814489917128748) (lf 61026049810447) (lf 61026049810447)) (node (lf 104576584825608356753915930) (lf 1071960072789655564) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17249067249)) (node (node (lf 13624500363) (lf 9371864802941729341456) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550665754) (lf 8322285626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 7674593222366639472676) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 14295408773) (lf 131948912001048) (lf 14295408773) (lf 14295408773)) (node (lf 99135754527527676485877768) (lf 950357389318963242) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080994218402152620) (lf 7231970444888118886438) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 107212047712272)) (node (node (lf 22542605918217) (lf 783720896249823272) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 1044909887320358920) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 8707718990081450033212) (lf 16846332147) (lf 16846332147)) (lf 1080971124496269356))) (node (node (node (lf 7158066364012550996100) (lf 783705503087001616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 95661404373038) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510321749) (lf 6936741461720796839950) (lf 6510321749) (lf 6510321749)) (lf 3293453)) (node (node (lf 96216999387271) (lf 86865042718744) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638307647519) (lf 9372026965513663807564) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911015) (lf 855774093315014692) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 10671579283) (lf 139646433230872) (lf 10671579283) (lf 10671579283)) (node (lf 13758980235) (lf 140752454680624) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735783) (lf 1153014971685535786) (lf 140203907735783) (lf 140203907735783)) (lf 95668450738200)) (node (node (lf 783720904639398026) (lf 3892756520) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1080978823225868432) (lf 9002947931467330224136) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783975) (lf 9445831947411052724284) (lf 17114783975) (lf 17114783975)) (lf 109964249595958))) (node (node (node (lf 2617319431) (lf 774698307187736592) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 918829987938271278) (lf 1466419) (lf 1466419)) (node (lf 8657838161) (lf 7010501419716539875348) (lf 8657838161) (lf 8657838161)) (lf 3227943)) (node (node (lf 1140973581) (lf 139646432772120) (lf 1140973581) (lf 1140973581)) (node (lf 1614019) (lf 1044957718224109576) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 8560136017098110894116) (lf 1925227) (lf 1925227)) (lf 3342697)) (node (node (lf 8191210140077751713934) (lf 7822194193255813709854) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1062970472097464516) (lf 1044909887320064008) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946281) (lf 1098976173398310960) (lf 62129856946281) (lf 62129856946281)) (lf 89620801306654)) (node (node (lf 33538393350181) (lf 8322285608) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002017000365523092) (lf 855774093314916364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816755) (lf 131954482479162))) (node (node (node (lf 79791760605864921497911300) (lf 1143993478645465104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7852040213) (lf 112156629106742) (lf 7852040213) (lf 7852040213)) (node (lf 1925315) (lf 7674647256766074994708) (lf 1925315) (lf 1925315)) (lf 3391797)) (node (node (lf 5435957257) (lf 954858784151683096) (lf 5435957257) (lf 5435957257)) (node (lf 8412634141899923931268) (lf 950352990869733412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930637) (lf 6567806593440074252326) (lf 68727060930637) (lf 68727060930637)) (lf 3391869)) (node (node (lf 88255274378863047984037892) (lf 86867861520414) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535523155985) (lf 9002749773083725561864) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926083956785) (lf 1099008059235991600) (lf 70926083956785) (lf 70926083956785)) (lf 13086703656)) (node (node (lf 129754989961386) (lf 927836086473244716) (lf 129754989961386) (lf 129754989961386)) (node (lf 1630359) (lf 1153014971685486604) (lf 1630359) (lf 1630359)) (lf 115457101795695841518534718) (lf 10939760736)))) (node (node (node (node (lf 1106053) (lf 711647908646338576) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122137102) (lf 918828888426643500) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 2056413) (lf 1062963868517138444) (lf 2056413) (lf 2056413)) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 954842292282884112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094124077) (lf 8855355999663247949896) (lf 4094124077) (lf 4094124077)) (node (lf 16443613413) (lf 6567806592340562624548) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 3691192343) (lf 109959484866584) (lf 3691192343) (lf 3691192343)) (node (lf 114912455598217) (lf 1044951123436044330) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994217999302828) (lf 9002857875967457067046) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 107212047859728)) (node (node (lf 57727112241161) (lf 918828887084204072) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595529) (lf 7010609499510527197192) (lf 132505178595529) (lf 132505178595529)) (node (lf 9224480056519836713138) (lf 9002893916859104002108) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144021519279570988))) (node (node (node (lf 4630585349) (lf 927820693310341136) (lf 4630585349) (lf 4630585349)) (node (lf 26941189333009) (lf 95663954509870) (lf 26941189333009) (lf 26941189333009)) (node (lf 8389369941) (lf 6936777490517815869454) (lf 8389369941) (lf 8389369941)) (lf 3424537)) (node (node (lf 113811198713999) (lf 1080950779503951896) (lf 113811198713999) (lf 113811198713999)) (node (lf 11732696719070832476190) (lf 116556554829908) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 62129453998121) (lf 1062939679261065252) (lf 62129453998121) (lf 62129453998121)) (lf 3408225)) (node (node (lf 12617728148) (lf 774706000279437342) (lf 12617728148) (lf 12617728148)) (node (lf 42336231399437) (lf 1153037515701092412) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 7010609518202224869418) (lf 140203907735727) (lf 140203907735727)) (lf 109964249595928)) (node (node (lf 1053937981793255562) (lf 139646432886824) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728707) (lf 846754799297871884) (lf 1728707) (lf 1728707)) (node (lf 17248985321) (lf 9445795929609149972560) (lf 17248985321) (lf 17248985321)) (lf 13087014966))) (node (node (node (lf 11208302727) (lf 783705503623921680) (lf 11208302727) (lf 11208302727)) (node (lf 16241811618) (lf 9371900848231422787630) (lf 16241811618) (lf 16241811618)) (node (lf 827459) (lf 9445471637450629873684) (lf 827459) (lf 827459)) (lf 3162411)) (node (node (lf 26939175854089) (lf 900814488306286616) (lf 26939175854089) (lf 26939175854089)) (node (lf 46734412161093) (lf 122606955347980) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960491) (lf 8707718976887310499876) (lf 7449960491) (lf 7449960491)) (lf 3342701)) (node (node (lf 6509764625) (lf 9371720695450234617886) (lf 6509764625) (lf 6509764625)) (node (lf 100949364644900102929465414) (lf 7010402333927667777544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 70926084202601) (lf 936852081955274800) (lf 70926084202601) (lf 70926084202601)) (lf 927848736225869854)) (node (node (lf 59927477755949) (lf 139646433460264) (lf 59927477755949) (lf 59927477755949)) (node (lf 729111) (lf 1071946878649925644) (lf 729111) (lf 729111)) (lf 70926889558077) (lf 109964249792584))) (node (node (node (lf 900799099506311300) (lf 1080943082922786832) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638307680295) (lf 1080980466318344246) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929278100447367282850) (lf 8707709960891962720276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 9731948680) (lf 1144009971319816216) (lf 9731948680) (lf 9731948680)) (node (lf 5302198343) (lf 950362886474530852) (lf 5302198343) (lf 5302198343)) (node (lf 110016824881924623630630988) (lf 801731996492890150) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3539325)) (node (node (lf 1026915284114751620) (lf 9371846796239801221150) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192783) (lf 7010510420318724866056) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363565) (lf 8560136024794692288562) (lf 141303419363565) (lf 141303419363565)) (lf 783720904101576748)) (node (node (lf 34637904994347) (lf 94566321930284) (lf 34637904994347) (lf 34637904994347)) (node (lf 6510288981) (lf 107756703318028) (lf 6510288981) (lf 6510288981)) (lf 9445881521099733975230) (lf 139651063988320)))) (node (node (node (node (lf 1597573) (lf 711647909854298128) (lf 1597573) (lf 1597573)) (node (lf 105015105904783) (lf 8855392013067104190508) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728715) (lf 1153055653616320524) (lf 1728715) (lf 1728715)) (lf 3178761)) (node (node (lf 1171471) (lf 1080943082923098128) (lf 1171471) (lf 1171471)) (node (lf 1548461) (lf 8855365009061525962828) (lf 1548461) (lf 1548461)) (node (lf 16443547813) (lf 7674611236765148987428) (lf 16443547813) (lf 16443547813)) (lf 3457359)) (node (node (lf 86871553228934) (lf 1080976068271767576) (lf 86871553228934) (lf 86871553228934)) (node (lf 8560262142083443769540) (lf 1153037514493132842) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856700463) (lf 9445588740936546369574) (lf 62129856700463) (lf 62129856700463)) (lf 1080971122617221136)) (node (node (lf 57727649128457) (lf 1080958476085461032) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724066449) (lf 8781496930589865377800) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443547861) (lf 8781587031169715273788) (lf 16443547861) (lf 16443547861)) (lf 107214061125678))) (node (node (node (lf 4630814725) (lf 1143993478645350416) (lf 4630814725) (lf 4630814725)) (node (lf 62125695672361) (lf 918829986595946542) (lf 62125695672361) (lf 62125695672361)) (node (lf 1810637) (lf 8781496933888400261134) (lf 1810637) (lf 1810637)) (lf 3490079)) (node (node (lf 6420178585566483398790) (lf 95660598951960) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 140200551768223) (lf 131949717749856) (lf 140200551768223) (lf 140200551768223)) (node (lf 13282160193960348811304) (lf 6936777502612443775012) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3514795)) (node (node (lf 120958896783508) (lf 86867861372958) (lf 120958896783508) (lf 120958896783508)) (node (lf 59928551661581) (lf 1099008066416705644) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773255855) (lf 8707718980185845383210) (lf 140203773255855) (lf 140203773255855)) (lf 13087014936)) (node (node (lf 26941055131661) (lf 954873077803057192) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 846758097832804364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105577) (lf 9003083094431732973676) (lf 2105577) (lf 2105577)) (lf 13087244342))) (node (node (node (lf 13355835527) (lf 783705508321542160) (lf 13355835527) (lf 13355835527)) (node (lf 4094058517) (lf 1080959576402952238) (lf 4094058517) (lf 4094058517)) (node (lf 1925349) (lf 765693303735009300) (lf 1925349) (lf 1925349)) (lf 3326251)) (node (node (lf 44533509398543) (lf 94564442800152) (lf 44533509398543) (lf 44533509398543)) (node (lf 117111747322053) (lf 129756532932620) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726091) (lf 9002947946860493013028) (lf 15906726091) (lf 15906726091)) (lf 3457393)) (node (node (lf 417827) (lf 954849988058726430) (lf 417827) (lf 417827)) (node (lf 8191291231262545068174) (lf 6272631650169745866760) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856716849) (lf 1098981670956531760) (lf 62129856716849) (lf 62129856716849)) (lf 107212987924510)) (node (node (lf 59926403915789) (lf 7600842279266732589100) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777875) (lf 1044926379994693644) (lf 1777875) (lf 1777875)) (lf 114852675792889672121417788) (lf 954876383787122766))) (node (node (node (lf 109960827576452) (lf 7600959357463881646096) (lf 109960827576452) (lf 109960827576452)) (node (lf 11437512784544503480342) (lf 131949717749814) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047258181) (lf 8707800032884510294036) (lf 7047258181) (lf 7047258181)) (lf 3506487)) (node (node (lf 13959831688) (lf 6442893336) (lf 13959831688) (lf 13959831688)) (node (lf 15503843527) (lf 1062972118612672548) (lf 15503843527) (lf 15503843527)) (node (lf 132507057873101) (lf 1044926379994775590) (lf 132507057873101) (lf 132507057873101)) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 954849988864278558) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418185) (lf 765686706665242632) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731837160) (lf 8560145031993947045938) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 94568939208748)) (node (node (lf 26941189316623) (lf 927836086473277484) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973286937) (lf 140746078683148) (lf 5973286937) (lf 5973286937)) (lf 2105473) (lf 79167521751056)))) (node (node (node (node (lf 1204363) (lf 8855148803294062952464) (lf 1204363) (lf 1204363)) (node (lf 131404458746023) (lf 94566322274348) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663131) (lf 6936714440123032567822) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 81605370723237347941498886) (lf 9372026932528314974224) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 69823216705591) (lf 1080976068271931468) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927719) (lf 9002776810074652622884) (lf 7449927719) (lf 7449927719)) (lf 3539285)) (node (node (lf 3959676955) (lf 1080980466318344216) (lf 3959676955) (lf 3959676955)) (node (lf 8560262142083443769480) (lf 127558314950704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110621361578709332567834670) (lf 855777391849898026) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 10939072536)) (node (node (lf 90067113590792198824411146) (lf 95661404307496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 941365585509941392) (lf 7674728314962298044424) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023667) (lf 8781713131959281877052) (lf 2023667) (lf 2023667)) (lf 107214061666350))) (node (node (node (lf 11074183301) (lf 7379472327789397770256) (lf 11074183301) (lf 11074183301)) (node (lf 91882494582086001678942224) (lf 1080959575597203502) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 778271) (lf 6272631656766815633428) (lf 778271) (lf 778271)) (lf 3309861)) (node (node (lf 7600842271574581174406) (lf 116553870016536) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 2105535) (lf 950352988990685192) (lf 2105535) (lf 2105535)) (node (lf 16175145189) (lf 9002812838871671652388) (lf 16175145189) (lf 16175145189)) (lf 3178857)) (node (node (lf 999886538786652302) (lf 6420241643651337650206) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 130306960662733) (lf 74770012012552) (lf 130306960662733) (lf 130306960662733)) (node (lf 9372026984762365821102) (lf 9445795908718429044778) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 139651063988248)) (node (node (lf 59926403964965) (lf 1144026463994478632) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470204565) (lf 765702099425329164) (lf 134704470204565) (lf 134704470204565)) (lf 2056315) (lf 112163272884282))) (node (node (node (lf 22541666230281) (lf 954842291477331984) (lf 22541666230281) (lf 22541666230281)) (node (lf 7852154901) (lf 131948912001078) (lf 7852154901) (lf 7852154901)) (node (lf 1925351) (lf 1062930883168043028) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 3288473613) (lf 95661135872024) (lf 3288473613) (lf 3288473613)) (node (lf 125908377247941) (lf 122605076348942) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943787) (lf 9003074047650059616292) (lf 16040943787) (lf 16040943787)) (lf 3449251)) (node (node (lf 1466531) (lf 1144001175226859550) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 7674584199774221926408) (lf 1712209) (lf 1712209)) (node (lf 70926084186161) (lf 1153025966801928240) (lf 70926084186161) (lf 70926084186161)) (lf 95668450738216)) (node (node (lf 130304812884139) (lf 783720901484331052) (lf 130304812884139) (lf 130304812884139)) (node (lf 1777815) (lf 855777391849848844) (lf 1777815) (lf 1777815)) (lf 115457138711704186634747998) (lf 1080980471888609364))) (node (node (node (lf 2885804043) (lf 9371846788543219826704) (lf 2885804043) (lf 2885804043)) (node (lf 34638576115755) (lf 112156629106746) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315693605) (lf 6272640672762163413028) (lf 7315693605) (lf 7315693605)) (lf 3440955)) (node (node (lf 12013723795) (lf 109955995090968) (lf 12013723795) (lf 12013723795)) (node (lf 57729796874309) (lf 1004406082137194534) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823917) (lf 8781451911086266007590) (lf 132507057823917) (lf 132507057823917)) (lf 3244417)) (node (node (lf 1035923583015338118) (lf 1144001175227203614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418129) (lf 846751500763267080) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011597586640) (lf 9002947954557074407474) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 927836092177694764)) (node (node (lf 61026184060943) (lf 94566321963052) (lf 61026184060943) (lf 61026184060943)) (node (lf 761883) (lf 1153019369732063244) (lf 761883) (lf 761883)) (lf 70926889525345) (lf 79168729710608))))) (node (node (node (node (node (lf 90117) (lf 1080943082922508304) (lf 90117) (lf 90117)) (node (lf 34637770711055) (lf 900814491796176940) (lf 34637770711055) (lf 34637770711055)) (node (lf 1827037) (lf 1098981670956531724) (lf 1827037) (lf 1827037)) (lf 2105585)) (node (node (lf 909820593553129611) (lf 927820694518611984) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 94905178124558541550600218) (lf 139646433230906) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 8560036937906308562980) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 116558232961156) (lf 8321974296) (lf 116558232961156) (lf 116558232961156)) (node (lf 114912455614601) (lf 950363986388828202) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855504637150434525356) (lf 7674692302657953431590) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 774708755769425936)) (node (node (lf 57727112241189) (lf 94561624227880) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858317001) (lf 1062924286098276360) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 9445588753031174275132) (lf 16443662515) (lf 16443662515)) (lf 94568939749420))) (node (node (node (lf 1089541) (lf 79168461406224) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 918829986595913774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510321741) (lf 846754799298150414) (lf 6510321741) (lf 6510321741)) (lf 3326221)) (node (node (lf 113809185431687) (lf 86865311154200) (lf 113809185431687) (lf 113809185431687)) (node (lf 69823216672815) (lf 1080977167783559246) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577781927) (lf 882795691481890852) (lf 16577781927) (lf 16577781927)) (lf 3490139)) (node (node (lf 10671579275) (lf 131949717749784) (lf 10671579275) (lf 10671579275)) (node (lf 13893197963) (lf 1062972119552196658) (lf 13893197963) (lf 13893197963)) (node (lf 132507192058063) (lf 6936777505910978658346) (lf 132507192058063) (lf 132507192058063)) (lf 107214061027352)) (node (node (lf 1053937981860438178) (lf 112155286749224) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 696403) (lf 9445669789237164769288) (lf 696403) (lf 696403)) (node (lf 2023669) (lf 9445777905315035807806) (lf 2023669) (lf 2023669)) (lf 112163272884278))) (node (node (node (lf 2617368583) (lf 8855211853688846254096) (lf 2617368583) (lf 2617368583)) (node (lf 3959873587) (lf 927837187193028654) (lf 3959873587) (lf 3959873587)) (node (lf 106390194929471084095537232) (lf 7674584206371291693076) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3309863)) (node (node (lf 26939175854093) (lf 783720896249823256) (lf 26939175854093) (lf 26939175854093)) (node (lf 1630403) (lf 116009482878988) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 8707709969688055742500) (lf 7449976939) (lf 7449976939)) (lf 3178861)) (node (node (lf 2080579601) (lf 774706003769131038) (lf 2080579601) (lf 2080579601)) (node (lf 1062970472298815684) (lf 1098953083653816328) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 70926084202605) (lf 1153019369732063280) (lf 70926084202605) (lf 70926084202605)) (lf 107212987351070)) (node (node (lf 26941055082509) (lf 139646433230888) (lf 26941055082509) (lf 26941055082509)) (node (lf 729171) (lf 936838887815544844) (lf 729171) (lf 729171)) (lf 17114816747) (lf 13087244346))) (node (node (node (lf 110510650499207) (lf 918813493921529872) (lf 110510650499207) (lf 110510650499207)) (node (lf 1387141673934684180) (lf 1080976068271767606) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1925283) (lf 9002812830075578630164) (lf 1925283) (lf 1925283)) (lf 3424565)) (node (node (lf 44533509398537) (lf 95663954444312) (lf 44533509398537) (lf 44533509398537)) (node (lf 8412670170696942895236) (lf 1004396186398179364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68727060930605) (lf 6936741474914936373286) (lf 68727060930605) (lf 68727060930605)) (lf 3416479)) (node (node (lf 94569074278532) (lf 1080950779504181278) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750412361) (lf 6272640657369000624136) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225898279995991998988336) (lf 1153051255569743920) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 113262784528424)) (node (node (lf 129754989961380) (lf 954857684640120876) (lf 129754989961380) (lf 129754989961380)) (node (lf 2023575) (lf 97859890708492) (lf 2023575) (lf 2023575)) (lf 141304358985975) (lf 8322285635)))) (node (node (node (node (lf 1138821) (lf 6346391609265000529936) (lf 1138821) (lf 1138821)) (node (lf 105015105904807) (lf 8855355984270085161004) (lf 105015105904807) (lf 105015105904807)) (node (lf 1810587) (lf 1098992666072973324) (lf 1810587) (lf 1810587)) (lf 3318163)) (node (node (lf 9887797121270329483274) (lf 8855391997673941401616) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8389107771) (lf 8855365006862502707272) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 6936741473815424745508) (lf 15906676933) (lf 15906676933)) (lf 3424585)) (node (node (lf 3691241495) (lf 1144024264971190296) (lf 3691241495) (lf 3691241495)) (node (lf 128106595131529) (lf 1062965521945559082) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 9445579733737291612198) (lf 1957999) (lf 1957999)) (lf 954852740864573456)) (node (node (lf 26940786647049) (lf 927836086473162792) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858284177) (lf 7674692286165279014920) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 9445615774628938547260) (lf 2007157) (lf 2007157)) (lf 95668450803758))) (node (node (node (lf 2483134469) (lf 79171279978512) (lf 2483134469) (lf 2483134469)) (node (lf 62125695688745) (lf 1080959575597170734) (lf 62125695688745) (lf 62125695688745)) (node (lf 8389369933) (lf 7231970431693979353102) (lf 8389369933) (lf 8389369933)) (lf 3473689)) (node (node (lf 96217938911371) (lf 86869740339224) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819226783) (lf 1144030862041153620) (lf 12819226783) (lf 12819226783)) (node (lf 13282160193960349040712) (lf 1071946878650023972) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440993)) (node (node (lf 14765211796) (lf 783713199668396062) (lf 14765211796) (lf 14765211796)) (node (lf 59928551710733) (lf 1153024867290570812) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507191861423) (lf 8707709972986590625834) (lf 132507191861423) (lf 132507191861423)) (lf 112163272884248)) (node (node (lf 1417261) (lf 6442926120) (lf 1417261) (lf 1417261)) (node (lf 1990867) (lf 738671705165299724) (lf 1990867) (lf 1990867)) (node (lf 2105589) (lf 9003074085033454960744) (lf 2105589) (lf 2105589)) (lf 131952334995510))) (node (node (node (lf 13355786375) (lf 783705503892357136) (lf 13355786375) (lf 13355786375)) (node (lf 133052920774802) (lf 1080959575597514798) (lf 133052920774802) (lf 133052920774802)) (node (lf 876647) (lf 6567788569145960087572) (lf 876647) (lf 876647)) (lf 3195179)) (node (node (lf 44531361898505) (lf 918828887084204056) (lf 44531361898505) (lf 44531361898505)) (node (lf 97926681079912863791333380) (lf 14160363532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8255266859) (lf 9002866882067200196644) (lf 8255266859) (lf 8255266859)) (lf 3211631)) (node (node (lf 303139) (lf 783713200473751582) (lf 303139) (lf 303139)) (node (lf 131405666967751) (lf 7674485120582419595272) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913457) (lf 1044938474622779440) (lf 62129856913457) (lf 62129856913457)) (lf 107212987695134)) (node (node (lf 59926672416781) (lf 783720896786710572) (lf 59926672416781) (lf 59926672416781)) (node (lf 974919) (lf 1098968476816801804) (lf 974919) (lf 974919)) (lf 70926889492541) (lf 1080973874818842696))) (node (node (node (lf 900799099506311300) (lf 79173159174160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437260579116744491030) (lf 131948912312374) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1876069) (lf 9002857866071852417044) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 114358941237384) (lf 3892756504) (lf 114358941237384) (lf 114358941237384)) (node (lf 13893181639) (lf 1004406082002976804) (lf 13893181639) (lf 13893181639)) (node (lf 110016824881924623630630956) (lf 846767993437683750) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359103)) (node (node (lf 30239724216359) (lf 7822338308443889827870) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412305) (lf 7674593206973476683784) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107217) (lf 8707709977384637136946) (lf 132507192107217) (lf 132507192107217)) (lf 878297596391964716)) (node (node (lf 26941189349391) (lf 1144008871808253996) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973385241) (lf 114354578391052) (lf 5973385241) (lf 5973385241)) (lf 9445881521099197104318) (lf 131954482577520)))) (node (node (node (node (lf 1138823) (lf 7526983229984559317008) (lf 1138823) (lf 1138823)) (node (lf 131404458746027) (lf 954857687324721196) (lf 131404458746027) (lf 131404458746027)) (node (lf 2056403) (lf 6936642382528994508814) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 43433863553039) (lf 79173159485456) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564735) (lf 954875277631717452) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 8560054952304818077732) (lf 15369543845) (lf 15369543845)) (lf 3391829)) (node (node (lf 1677893641) (lf 112158508154904) (lf 1677893641) (lf 1677893641)) (node (lf 7969930299079227113608) (lf 116011093688368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438324271) (lf 8560226090190170095654) (lf 69826438324271) (lf 69826438324271)) (lf 107212048400400)) (node (node (lf 10920688686960707141640) (lf 94566321848360) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 132505178579089) (lf 9445579717244617195528) (lf 132505178579089) (lf 132505178579089)) (node (lf 134706416615636) (lf 9445669817824467091516) (lf 134706416615636) (lf 134706416615636)) (lf 95668451147822))) (node (node (node (lf 10000343173) (lf 6420241635954756255760) (lf 10000343173) (lf 10000343173)) (node (lf 62125695639569) (lf 927837185984905262) (lf 62125695639569) (lf 62125695639569)) (node (lf 794719) (lf 9002857862773317533710) (lf 794719) (lf 794719)) (lf 3178789)) (node (node (lf 7600770206283894702214) (lf 3624206360) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 139650795946142) (lf 1144046255204073568) (lf 139650795946142) (lf 139650795946142)) (node (lf 13282160193960214593576) (lf 7010564478907416199204) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3162467)) (node (node (lf 14765490324) (lf 1080950779504033822) (lf 14765490324) (lf 14765490324)) (node (lf 59929625468941) (lf 639585914816921608) (lf 59929625468941) (lf 59929625468941)) (node (lf 9372026984762366017742) (lf 8781505956480817807402) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 131952334995480)) (node (node (lf 59926672416811) (lf 1144024264971190312) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762089264516544363790356) (lf 1062930883167813644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2105561) (lf 9445831973799331790956) (lf 2105561) (lf 2105561)) (lf 139648916504630))) (node (node (node (lf 11208417415) (lf 9371729694952907980816) (lf 11208417415) (lf 11208417415)) (node (lf 7852236851) (lf 9372026949020989390894) (lf 7852236851) (lf 7852236851)) (node (lf 1990885) (lf 8707628896098669903892) (lf 1990885) (lf 1990885)) (lf 3457327)) (node (node (lf 1140957193) (lf 1080958476085461016) (lf 1140957193) (lf 1140957193)) (node (lf 112713432342661) (lf 129757338238988) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726059) (lf 8707908128071660404772) (lf 15906726059) (lf 15906726059)) (lf 3482023)) (node (node (lf 1351843) (lf 86867861487646) (lf 1351843) (lf 1351843)) (node (lf 8781650092566125297806) (lf 738665108900970504) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186217) (lf 1153024867290284080) (lf 70926084186217) (lf 70926084186217)) (lf 1144021518340046878)) (node (node (lf 59927477723149) (lf 7822203208151649861676) (lf 59927477723149) (lf 59927477723149)) (node (lf 1827033) (lf 93461709930508) (lf 1827033) (lf 1827033)) (lf 114852565098911132447113276) (lf 113262784675918))) (node (node (node (lf 1138699) (lf 900799096754339856) (lf 1138699) (lf 1138699)) (node (lf 34638710399027) (lf 1144046255204073526) (lf 34638710399027) (lf 34638710399027)) (node (lf 7047258149) (lf 9002947938064399990804) (lf 7047258149) (lf 7047258149)) (lf 3522871)) (node (node (lf 10134659219) (lf 131948911968280) (lf 10134659219) (lf 10134659219)) (node (lf 15503777927) (lf 1153044111160246308) (lf 15503777927) (lf 15503777927)) (node (lf 132507057873069) (lf 1153012772662280230) (lf 132507057873069) (lf 132507057873069)) (lf 3473791)) (node (node (lf 127005338427527) (lf 9371900839435329765406) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388905489) (lf 7010528434717234380808) (lf 44535388905489) (lf 44535388905489)) (node (lf 1085498367919587536) (lf 8707718984583891894322) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 107213926907948)) (node (node (lf 61026184060967) (lf 954857684640153644) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564368585) (lf 846774590507466764) (lf 14564368585) (lf 14564368585)) (lf 70927023841393) (lf 774698303697911824)))) (node (node (node (node (lf 1335435) (lf 711647914283483152) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 1144008871808598060) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056347) (lf 8707601871202370748430) (lf 2056347) (lf 2056347)) (lf 3178765)) (node (node (lf 87420906365067) (lf 1143993478646038544) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638576082975) (lf 112158508318796) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040927463) (lf 9445498667844487168036) (lf 16040927463) (lf 16040927463)) (lf 3359063)) (node (node (lf 1302683) (lf 116556554731544) (lf 1302683) (lf 1302683)) (node (lf 8560262142083443753096) (lf 129756532932656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110620845065368920025317422) (lf 882798990016774186) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 13086556184)) (node (node (lf 90068884532267570048622626) (lf 95663954444328) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8855378520966094717072) (lf 8560226073697495678984) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2089207) (lf 9003074060844199149628) (lf 2089207) (lf 2089207)) (lf 1144009973803499566))) (node (node (node (lf 13221666949) (lf 7527046280379342618640) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914795126800) (lf 95665833590830) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1827023) (lf 738671705970737172) (lf 1827023) (lf 1827023)) (lf 3326245)) (node (node (lf 7600842271574514024582) (lf 6442778648) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2105533) (lf 122604673695752) (lf 2105533) (lf 2105533)) (node (lf 132506789388489) (lf 9445534696641506197540) (lf 132506789388489) (lf 132506789388489)) (lf 3211625)) (node (node (lf 999903581552459926) (lf 774706000950558750) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 990906280989769924) (lf 801715503818178568) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9372026984762097385646) (lf 846774590507466800) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 107212987236382)) (node (node (lf 33538124898317) (lf 113256140750888) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002018649834406084) (lf 90163174998028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523849851) (lf 113262784528442))) (node (node (node (lf 40133852274697) (lf 79171280093200) (lf 40133852274697) (lf 40133852274697)) (node (lf 4093943829) (lf 109957605818422) (lf 4093943829) (lf 4093943829)) (node (lf 1990887) (lf 1098959680723877908) (lf 1990887) (lf 1990887)) (lf 3309873)) (node (node (lf 5435957261) (lf 95661404307480) (lf 5435957261) (lf 5435957261)) (node (lf 117111747289221) (lf 1004407180038225934) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846250155) (lf 9445795905419894161444) (lf 16846250155) (lf 16846250155)) (lf 3187075)) (node (node (lf 1351717) (lf 900806791725006878) (lf 1351717) (lf 1351717)) (node (lf 44535523156041) (lf 8560027915313891016712) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 1062957271447273520) (lf 62129722499121) (lf 62129722499121)) (lf 10939187240)) (node (node (lf 130304812884133) (lf 9371729710346070769708) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728711) (lf 882798990016725004) (lf 1728711) (lf 1728711)) (lf 115457138711704186634616894) (lf 131952334995552))) (node (node (node (lf 10403045515) (lf 7600977371862391160848) (lf 10403045515) (lf 10403045515)) (node (lf 34638576050203) (lf 113256140750906) (lf 34638576050203) (lf 34638576050203)) (node (lf 7852564549) (lf 747687701318516772) (lf 7852564549) (lf 7852564549)) (lf 3506491)) (node (node (lf 1220629) (lf 112155286781976) (lf 1220629) (lf 1220629)) (node (lf 44535120437257) (lf 1004407181648838694) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057627309) (lf 9002812839971183280166) (lf 132507057627309) (lf 132507057627309)) (lf 89619861536784)) (node (node (lf 126455045701766) (lf 1080950780309930014) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192777) (lf 855758700152225800) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679219) (lf 9445795913116475555890) (lf 7852679219) (lf 7852679219)) (lf 927848737165393964)) (node (node (lf 34637770743847) (lf 1144008871808286764) (lf 34637770743847) (lf 34637770743847)) (node (lf 680011) (lf 936852081955274764) (lf 680011) (lf 680011)) (lf 1729453183732678752) (lf 918813493921251344))))) (node (node (node (node (node (lf 90119) (lf 79173158895632) (lf 90119) (lf 90119)) (node (lf 61027123585063) (lf 7600977387255553949740) (lf 61027123585063) (lf 61027123585063)) (node (lf 1810643) (lf 1153024867290284044) (lf 1810643) (lf 1810643)) (lf 3187075)) (node (node (lf 9887652990688889487364) (lf 8855364976076177129488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 94905178124557991190806554) (lf 1144046255204073530) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638241477) (lf 8707610890496253411364) (lf 15638241477) (lf 15638241477)) (lf 3227973)) (node (node (lf 1237015) (lf 139646432919576) (lf 1237015) (lf 1237015)) (node (lf 128106595147913) (lf 950367284923760682) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218401956012) (lf 8560136018197622521894) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 878296495001272336)) (node (node (lf 26940786663433) (lf 94561892663336) (lf 26940786663433) (lf 26940786663433)) (node (lf 132505178595533) (lf 7674647250169005228040) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577880243) (lf 7674728343549600366652) (lf 16577880243) (lf 16577880243)) (lf 107213927448620))) (node (node (node (lf 872488965) (lf 79168729841680) (lf 872488965) (lf 872488965)) (node (lf 1071961176664227982) (lf 927837185984872494) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389402717) (lf 855761998687109134) (lf 8389402717) (lf 8389402717)) (lf 3162383)) (node (node (lf 96217938927759) (lf 954849988058529816) (lf 96217938927759) (lf 96217938927759)) (node (lf 69823216672799) (lf 1144027563506270286) (lf 69823216672799) (lf 69823216672799)) (node (lf 15503777959) (lf 936838887815643172) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 12684845205) (lf 1144046255204073496) (lf 12684845205) (lf 12684845205)) (node (lf 1679437) (lf 1004407183125233724) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 7010564482205951082538) (lf 132507192058031) (lf 132507192058031)) (lf 13086670872)) (node (node (lf 8633859947400709554314) (lf 6442893352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 942163) (lf 738668406630367244) (lf 942163) (lf 942163)) (node (lf 2105591) (lf 8707800059272789360708) (lf 2105591) (lf 2105591)) (lf 113262784528438))) (node (node (node (lf 9597689991) (lf 774698309066784784) (lf 9597689991) (lf 9597689991)) (node (lf 3959840787) (lf 954858784957300782) (lf 3959840787) (lf 3959840787)) (node (lf 843877) (lf 8707601874500905631764) (lf 843877) (lf 843877)) (lf 3326247)) (node (node (lf 44531361898509) (lf 94561624227864) (lf 44531361898509) (lf 44531361898509)) (node (lf 1663171) (lf 122606552645644) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 9002857874867945439268) (lf 8255283307) (lf 8255283307)) (lf 3244397)) (node (node (lf 6509813785) (lf 8855211861385427648542) (lf 6509813785) (lf 6509813785)) (node (lf 1695823) (lf 639585917098639368) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 855787287454646320) (lf 62129856946257) (lf 62129856946257)) (lf 107212987383838)) (node (node (lf 59926672416805) (lf 131949717749800) (lf 59926672416805) (lf 59926672416805)) (node (lf 729159) (lf 1044925280483049484) (lf 729159) (lf 729159)) (lf 139654823035114) (lf 139651063988282))) (node (node (node (lf 110510650499205) (lf 954842291477364752) (lf 110510650499205) (lf 110510650499205)) (node (lf 1387172460931465236) (lf 1080977167783411766) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1990851) (lf 9445534687845413175316) (lf 1990851) (lf 1990851)) (lf 3506485)) (node (node (lf 5436219409) (lf 1080959575597105176) (lf 5436219409) (lf 5436219409)) (node (lf 8412670172895966150788) (lf 116009482977316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722466349) (lf 7010528451209908797478) (lf 62129722466349) (lf 62129722466349)) (lf 3441021)) (node (node (lf 125355869642914) (lf 86869740568606) (lf 125355869642914) (lf 125355869642914)) (node (lf 62127843434569) (lf 747672308155727880) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991730552880) (lf 1153052355081388080) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 116561319460904)) (node (node (lf 1433647) (lf 94564442882092) (lf 1433647) (lf 1433647)) (node (lf 9076798002143725928598) (lf 103358119936012) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 140204578824383) (lf 13087244384)))) (node (node (node (node (lf 1204357) (lf 6420178585559972954128) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 927836087681400876) (lf 96218744414351) (lf 96218744414351)) (node (lf 2056415) (lf 1099008059235991564) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 9887797121270128132100) (lf 954842294161932304) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 68723570860077) (lf 1144024264971386952) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 7010528450110397169700) (lf 15906676901) (lf 15906676901)) (lf 3457353)) (node (node (lf 10671546515) (lf 954875276826345496) (lf 10671546515) (lf 10671546515)) (node (lf 128107132035209) (lf 1071972721200316458) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574799) (lf 8781505954281794551846) (lf 69826572574799) (lf 69826572574799)) (lf 954870333050617872)) (node (node (lf 57727649128485) (lf 954857684640038952) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595473) (lf 8560136001704948105224) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566549) (lf 8560226102284798001212) (lf 8389566549) (lf 8389566549)) (lf 107214061092910))) (node (node (node (lf 4630618117) (lf 1080943082922639376) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688721) (lf 95665833558062) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804045) (lf 7674692289463813898254) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 96217938911367) (lf 1144001175226662936) (lf 96217938911367) (lf 96217938911367)) (node (lf 17114325167) (lf 1080980467123880020) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960349040680) (lf 1098968476816900132) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473761)) (node (node (lf 120958896783508) (lf 86865042800670) (lf 120958896783508) (lf 120958896783508)) (node (lf 44535388872717) (lf 1153044112770859068) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 8781496949281563050026) (lf 140203773485231) (lf 140203773485231)) (lf 113262784528408)) (node (node (lf 26941055131685) (lf 8321974312) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 765693303332175884) (lf 1728659) (lf 1728659)) (node (lf 2007273) (lf 9003083092232709718120) (lf 2007273) (lf 2007273)) (lf 131954482479158))) (node (node (node (lf 10134610055) (lf 7822203192758487072784) (lf 10134610055) (lf 10134610055)) (node (lf 133052920774802) (lf 95665833902126) (lf 133052920774802) (lf 133052920774802)) (node (lf 106994141370981130044981282) (lf 6936723450620822208532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331)) (node (node (lf 3288473615) (lf 927836086473162776) (lf 3288473615) (lf 3288473615)) (node (lf 97926681115941660810297348) (lf 14965669900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 9445588739837034741796) (lf 16040960235) (lf 16040960235)) (lf 3342703)) (node (node (lf 319523) (lf 783713203023888414) (lf 319523) (lf 319523)) (node (lf 131405666967695) (lf 7674512142180183867400) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926084202577) (lf 1062952873400696880) (lf 70926084202577) (lf 70926084202577)) (lf 1080971123556745246)) (node (node (lf 33538124849165) (lf 783720897055146028) (lf 33538124849165) (lf 33538124849165)) (node (lf 974871) (lf 1153011673150554124) (lf 974871) (lf 974871)) (lf 114852675792889672658419804) (lf 1080976073842098252))) (node (node (node (lf 109960357789828) (lf 1143993478645497872) (lf 109960357789828) (lf 109960357789828)) (node (lf 11437512784544503578662) (lf 8322285622) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7315726437) (lf 9445579723841686962196) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 13959831694) (lf 112155286749208) (lf 13959831694) (lf 13959831694)) (node (lf 15503794375) (lf 1044957720103157796) (lf 15503794375) (lf 15503794375)) (node (lf 110016382146554406048989228) (lf 855775192826642470) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 918821191845249054) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843434513) (lf 8560036922513145774088) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074449) (lf 9002857882564526833714) (lf 132507192074449) (lf 132507192074449)) (lf 94568939175980)) (node (node (lf 61026184060971) (lf 900814488306401324) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510288969) (lf 129749620228108) (lf 6510288969) (lf 6510288969)) (lf 9445881518900173848766) (lf 139651063988348)))) (node (node (node (node (lf 1204359) (lf 7822131135164449013776) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 9371900847131911159852) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728667) (lf 6272631653468280750094) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 43433863667727) (lf 1143993478645809168) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638576148527) (lf 954875279510765644) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449944167) (lf 8707628904894762926116) (lf 7449944167) (lf 7449944167)) (lf 3424597)) (node (node (lf 10330573011789929414664) (lf 113258019799064) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8560226109437932765320) (lf 122608163455024) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438291503) (lf 801734195516145706) (lf 69826438291503) (lf 69826438291503)) (lf 1144021517400522768)) (node (node (lf 1400875) (lf 1144008871808172072) (lf 1400875) (lf 1400875)) (node (lf 132505178546321) (lf 7674701293364533772296) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023543) (lf 8781695117560772362300) (lf 2023543) (lf 2023543)) (lf 107214061436974))) (node (node (node (lf 11074084997) (lf 774698304369164304) (lf 11074084997) (lf 11074084997)) (node (lf 11215841098488869093392) (lf 954858784151781422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 778319) (lf 9445579720543152078862) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 7600842263877932630150) (lf 3892641816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564861) (lf 139646433460320) (lf 1564861) (lf 1564861)) (node (lf 16175145191) (lf 7674647265562168016932) (lf 16175145191) (lf 16175145191)) (lf 3195235)) (node (node (lf 4228112399) (lf 86869740421150) (lf 4228112399) (lf 4228112399)) (node (lf 130306155323595) (lf 738665108095467528) (lf 130306155323595) (lf 130306155323595)) (node (lf 9372026984762366017710) (lf 8707746001783609655338) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 131954482479128)) (node (node (lf 33538124898341) (lf 112156629106728) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974726248130400632852) (lf 1153002877057400844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1908953) (lf 9445831974898843418734) (lf 1908953) (lf 1908953)) (lf 139651063988278))) (node (node (node (lf 13356032135) (lf 79168729956368) (lf 13356032135) (lf 13356032135)) (node (lf 3422855189) (lf 1144009971320455214) (lf 3422855189) (lf 3422855189)) (node (lf 1876163) (lf 801722100888240148) (lf 1876163) (lf 1876163)) (lf 3178801)) (node (node (lf 26939175837705) (lf 94566321848344) (lf 26939175837705) (lf 26939175837705)) (node (lf 125908377215173) (lf 140752454680588) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 9445777891021384646692) (lf 16846282987) (lf 16846282987)) (lf 3391859)) (node (node (lf 1368227) (lf 1080950779504148510) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125265038) (lf 6936714436824497684488) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 1062953972912341040) (lf 62129722695761) (lf 62129722695761)) (lf 94568939094056)) (node (node (lf 103915460059301) (lf 783720899605282860) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777863) (lf 801734195516096524) (lf 1777863) (lf 1777863)) (lf 2089087) (lf 113262784905294))) (node (node (node (lf 1006739467) (lf 8855337954478412857360) (lf 1006739467) (lf 1006739467)) (node (lf 34638710399019) (lf 109957605818426) (lf 34638710399019) (lf 34638710399019)) (node (lf 7852630117) (lf 9445795896623801139220) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 10403094675) (lf 8321941528) (lf 10403094675) (lf 10403094675)) (node (lf 8486430125394151096454) (lf 950352991003951142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307900154029) (lf 6936777503711955402790) (lf 130307900154029) (lf 130307900154029)) (lf 3506559)) (node (node (lf 95668720124038) (lf 1080950779504492574) (lf 95668720124038) (lf 95668720124038)) (node (lf 62128917192781) (lf 7674611221371986198536) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837136) (lf 9002866889763781591090) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 918828892922937388)) (node (node (lf 34637904994319) (lf 94564442914860) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777877) (lf 936846584397053964) (lf 1777877) (lf 1777877)) (lf 70927023841377) (lf 783705503086870544)))) (node (node (node (node (lf 1597579) (lf 9371657637358869921808) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 1080958476891324460) (lf 131404458745999) (lf 131404458745999)) (node (lf 9224371956932425629850) (lf 6936723447322287325198) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149)) (node (node (lf 96216999387275) (lf 86864103194648) (lf 96216999387275) (lf 96216999387275)) (node (lf 69823216705583) (lf 1144026463994642508) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638257831) (lf 801730896981262372) (lf 15638257831) (lf 15638257831)) (lf 3490135)) (node (node (lf 1269907) (lf 131948912312344) (lf 1269907) (lf 1269907)) (node (lf 5302231115) (lf 129757338239024) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735787) (lf 1062942977795948586) (lf 140203907735787) (lf 140203907735787)) (lf 94568939094040)) (node (node (lf 90068884478223274941366282) (lf 95665833492520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080978823360118928) (lf 8707800026287440527368) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023655) (lf 9445795918614033694780) (lf 2023655) (lf 2023655)) (lf 1144021519413788718))) (node (node (node (lf 13221798021) (lf 7600833256674315042832) (lf 13221798021) (lf 13221798021)) (node (lf 11216124826914795094032) (lf 1144009971319914542) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 2089183) (lf 6567779561946705330196) (lf 2089183) (lf 2089183)) (lf 3162407)) (node (node (lf 1187857) (lf 131948911853592) (lf 1187857) (lf 1187857)) (node (lf 17181425852) (lf 1004406080123928584) (lf 17181425852) (lf 17181425852)) (node (lf 16175145161) (lf 7010609514903689986084) (lf 16175145161) (lf 16175145161)) (lf 3228009)) (node (node (lf 999903581552459918) (lf 774706001218994206) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1062963875027697860) (lf 846751500762972168) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9372022478413690945710) (lf 855781789896425520) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 774708756708950046)) (node (node (lf 59927477723179) (lf 116554675683368) (lf 59927477723179) (lf 59927477723179)) (node (lf 8117540287063797563540) (lf 801730896981164044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389615675) (lf 10939531322))) (node (node (node (lf 40134926016521) (lf 1080943082922754064) (lf 40134926016521) (lf 40134926016521)) (node (lf 7852236837) (lf 1080973869248479286) (lf 7852236837) (lf 7852236837)) (node (lf 1892547) (lf 6936777493816350752788) (lf 1892547) (lf 1892547)) (lf 3326257)) (node (node (lf 44533509398541) (lf 900815587817930776) (lf 44533509398541) (lf 44533509398541)) (node (lf 8412670172896167502018) (lf 1071979316391034894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772246187) (lf 9445831934216913190948) (lf 15772246187) (lf 15772246187)) (lf 3219847)) (node (node (lf 3020234789) (lf 918821190502924318) (lf 3020234789) (lf 3020234789)) (node (lf 53331750412365) (lf 8707601867903835865096) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926084153393) (lf 1044949469739221040) (lf 70926084153393) (lf 70926084153393)) (lf 13086670888)) (node (node (lf 103365704237220) (lf 94561892745260) (lf 103365704237220) (lf 103365704237220)) (node (lf 1728663) (lf 1062942977795899404) (lf 1728663) (lf 1728663)) (lf 115457138711704186097745982) (lf 131954482479200))) (node (node (node (lf 11476787339) (lf 918813495263854608) (lf 11476787339) (lf 11476787339)) (node (lf 94902964506261946789871642) (lf 116554675683386) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852564517) (lf 6936723459416915230756) (lf 7852564517) (lf 7852564517)) (lf 3522875)) (node (node (lf 5704458261) (lf 113254932627480) (lf 5704458261) (lf 5704458261)) (node (lf 57729259970569) (lf 116009885630506) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 9445534697741017825318) (lf 130307497500845) (lf 130307497500845)) (lf 107212047581200)) (node (node (lf 1035923583015338118) (lf 9372026940224896368670) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750363153) (lf 882780298319101960) (lf 53331750363153) (lf 53331750363153)) (node (lf 111830139851395719213236274) (lf 9445831941913494585394) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 94568939520044)) (node (node (lf 25841409253391) (lf 7527172396562072010796) (lf 25841409253391) (lf 25841409253391)) (node (lf 1007691) (lf 1044938474622779404) (lf 1007691) (lf 1007691)) (lf 17249067249) (lf 927820693310210064))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1143993478645219344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61027123585039) (lf 7822338316140471222316) (lf 61027123585039) (lf 61027123585039)) (node (lf 1810635) (lf 1062953972912341004) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 9887797105876965343236) (lf 927820696397660176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1548349) (lf 7600977402648716738632) (lf 1548349) (lf 1548349)) (node (lf 15638241445) (lf 765702099828031524) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 2080579607) (lf 109957605818392) (lf 2080579607) (lf 2080579607)) (node (lf 128107132035269) (lf 950373881993625642) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 8707709970787567370278) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107212047826960)) (node (node (lf 57727649128487) (lf 900814488306286632) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858316945) (lf 9445534681248343408648) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315699) (lf 8560172059089269456956) (lf 16846315699) (lf 16846315699)) (lf 1144008874291871788))) (node (node (node (lf 2483101701) (lf 918813493921382416) (lf 2483101701) (lf 2483101701)) (node (lf 26941189365801) (lf 954858784151748654) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820749) (lf 1152999578522746894) (lf 6241820749) (lf 6241820749)) (lf 3293455)) (node (node (lf 113810124972175) (lf 86867861291032) (lf 113810124972175) (lf 113810124972175)) (node (lf 69823216607263) (lf 1080980466318442580) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266164902) (lf 1044925280483147812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457)) (node (node (lf 14832607381) (lf 139646433460248) (lf 14832607381) (lf 14832607381)) (node (lf 44535388921925) (lf 1153024867290472508) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735759) (lf 8707664936990316838954) (lf 140203907735759) (lf 140203907735759)) (lf 13086703640)) (node (node (lf 1053936882281627786) (lf 8321941544) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1745107) (lf 78068546912268) (lf 1745107) (lf 1745107)) (node (lf 2023657) (lf 9003074071839315427408) (lf 2023657) (lf 2023657)) (lf 10939531318))) (node (node (node (lf 10134560903) (lf 9371720687753653223440) (lf 10134560903) (lf 10134560903)) (node (lf 12013813906) (lf 954858786836348974) (lf 12013813906) (lf 12013813906)) (node (lf 876645) (lf 9002749779680795328532) (lf 876645) (lf 876645)) (lf 3457321)) (node (node (lf 1140973577) (lf 94561892663320) (lf 1140973577) (lf 1140973577)) (node (lf 1613893) (lf 116009885581324) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 9445579732637779984420) (lf 7315742763) (lf 7315742763)) (lf 3309933)) (node (node (lf 6509813777) (lf 774706005648179230) (lf 6509813777) (lf 6509813777)) (node (lf 61028331806735) (lf 6936615357632695353352) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946225) (lf 882808885621522480) (lf 62129856946225) (lf 62129856946225)) (lf 918841536971112478)) (node (node (lf 33538393350157) (lf 1144046255204073512) (lf 33538393350157) (lf 33538393350157)) (node (lf 974937) (lf 1062939679260966924) (lf 974937) (lf 974937)) (lf 70926889558125) (lf 918844288233209928))) (node (node (node (lf 79174032212100) (lf 79171280125968) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460931350548) (lf 116554675683382) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1597603) (lf 7231970434992514236436) (lf 1597603) (lf 1597603)) (lf 3522869)) (node (node (lf 114908697059465) (lf 95665833492504) (lf 114908697059465) (lf 114908697059465)) (node (lf 1630279) (lf 122606552743972) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 9445498668943998795814) (lf 68726792233005) (lf 68726792233005)) (lf 3506557)) (node (node (lf 125355399856260) (lf 1144001175226892318) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523123217) (lf 6936723444023752441864) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107241) (lf 7010609522600271380530) (lf 132507192107241) (lf 132507192107241)) (lf 13087014952)) (node (node (lf 26941189349415) (lf 1080958476085542956) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777753) (lf 104457765781516) (lf 1777753) (lf 1777753)) (lf 9445881521099734106334) (lf 139648916504672)))) (node (node (node (node (lf 1335429) (lf 711647909585862672) (lf 1335429) (lf 1335429)) (node (lf 131403384971431) (lf 954857685445673004) (lf 131403384971431) (lf 131403384971431)) (node (lf 1826971) (lf 1153051255569743884) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 9887797121270329483268) (lf 9371900831738748370960) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8389107757) (lf 927853679867445324) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 7231889378995314442276) (lf 16443547845) (lf 16443547845)) (lf 3359055)) (node (node (lf 10671546503) (lf 112156629106712) (lf 10671546503) (lf 10671546503)) (node (lf 128107668906121) (lf 1098994318964588586) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574767) (lf 9002866883166711824422) (lf 69826572574767) (lf 69826572574767)) (lf 107212048171024)) (node (node (lf 57727112224777) (lf 94564442800168) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178579145) (lf 8707709954294892953608) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662549) (lf 8707800054874742849596) (lf 16443662549) (lf 16443662549)) (lf 95668450836526))) (node (node (node (lf 4630683653) (lf 79173159026704) (lf 4630683653) (lf 4630683653)) (node (lf 26941055115281) (lf 1144009971319881774) (lf 26941055115281) (lf 26941055115281)) (node (lf 1810645) (lf 8560136005003482988558) (lf 1810645) (lf 1810645)) (lf 3522841)) (node (node (lf 113811198828687) (lf 94560953106456) (lf 113811198828687) (lf 113811198828687)) (node (lf 17114325151) (lf 9372026969911710318676) (lf 17114325151) (lf 17114325151)) (node (lf 108807456308923179341512744) (lf 1153011673150652452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490145)) (node (node (lf 14765490330) (lf 86865311236126) (lf 14765490330) (lf 14765490330)) (node (lf 59928820162573) (lf 1071979319612260414) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 9445579735936314867754) (lf 140203773452463) (lf 140203773452463)) (lf 116561319460888)) (node (node (lf 33538393350187) (lf 139646432919592) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135043605) (lf 81367081844748) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007257) (lf 9445831971600308535400) (lf 2007257) (lf 2007257)) (lf 10939760694))) (node (node (node (lf 11208351879) (lf 783705506442493968) (lf 11208351879) (lf 11208351879)) (node (lf 4094058533) (lf 1144009971320225838) (lf 4094058533) (lf 4094058533)) (node (lf 1892581) (lf 9002758786880050085908) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 5435957263) (lf 954857684640038936) (lf 5435957263) (lf 5435957263)) (node (lf 97926681115943859833552900) (lf 116011093688332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 8560226089090658467876) (lf 16846266603) (lf 16846266603)) (lf 3375473)) (node (node (lf 352291) (lf 86865311350814) (lf 352291) (lf 352291)) (node (lf 8781650092566125297862) (lf 6125057697579801018376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084202545) (lf 1071960072789655600) (lf 70926084202545) (lf 70926084202545)) (lf 89620801880094)) (node (node (lf 59927477723173) (lf 7379481350381815316524) (lf 59927477723173) (lf 59927477723173)) (node (lf 103367511432038938879508502) (lf 846767993437601804) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 114852675792889672658288700) (lf 112163273277516))) (node (node (node (lf 109960827576454) (lf 7527172381168909221904) (lf 109960827576454) (lf 109960827576454)) (node (lf 11437512784544503578646) (lf 139646433230902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7852597349) (lf 9002866873271107174420) (lf 7852597349) (lf 7852597349)) (lf 3473719)) (node (node (lf 114358941237384) (lf 116553870131224) (lf 114358941237384) (lf 114358941237384)) (node (lf 13490512007) (lf 1062965521542905892) (lf 13490512007) (lf 13490512007)) (node (lf 110016824881924623227781164) (lf 936839987327270950) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3408255)) (node (node (lf 88859811120685952419553314) (lf 918821193724297246) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 53331750395977) (lf 9445480638052814864392) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856721) (lf 9445579740334361378866) (lf 132507057856721) (lf 132507057856721)) (lf 107213926875180)) (node (node (lf 34637904994343) (lf 918828887084318764) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510288921) (lf 134148203610124) (lf 6510288921) (lf 6510288921)) (lf 9408965512754617893054) (lf 711647907975200784)))) (node (node (node (node (lf 1597575) (lf 711647912404434960) (lf 1597575) (lf 1597575)) (node (lf 105015105872015) (lf 1080958476085887020) (lf 105015105872015) (lf 105015105872015)) (node (lf 2056395) (lf 738668407435853838) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 81604190059559036492267526) (lf 1080943083728535568) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638576148511) (lf 9371900864724097204300) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047274535) (lf 8781415881189735350308) (lf 7047274535) (lf 7047274535)) (lf 3490133)) (node (node (lf 1269787) (lf 116554675683352) (lf 1269787) (lf 1269787)) (node (lf 8560262138234951729288) (lf 122608297689136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826438094895) (lf 846770192460939306) (lf 69826438094895) (lf 69826438094895)) (lf 107212987154456)) (node (node (lf 32438747504683) (lf 95661135872040) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080978823360118984) (lf 9445588724443871952904) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8523800631) (lf 9445777904215524180028) (lf 8523800631) (lf 8523800631)) (lf 1080971124630487086))) (node (node (node (lf 13221568645) (lf 774698304637599760) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914795126824) (lf 95663954542638) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1040479) (lf 8781505941087655018510) (lf 1040479) (lf 1040479)) (lf 3227941)) (node (node (lf 7600842271574581174410) (lf 112155286634520) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 17248542909) (lf 1004392885984198664) (lf 17248542909) (lf 17248542909)) (node (lf 132506789404873) (lf 8707664933691781955620) (lf 132506789404873) (lf 132506789404873)) (lf 3228003)) (node (node (lf 86441664369572064459407374) (lf 1144001175226744862) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 130306155323589) (lf 747672307484426248) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855513644349823500462) (lf 9003074050948594499626) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 13087244312)) (node (node (lf 24741897609229) (lf 1080976068271767592) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206549) (lf 747687700647411724) (lf 134705007206549) (lf 134705007206549)) (lf 1153056760913527000) (lf 109964249595962))) (node (node (node (lf 1122313) (lf 918813493921497104) (lf 1122313) (lf 1122313)) (node (lf 7852154917) (lf 6442926134) (lf 7852154917) (lf 7852154917)) (node (lf 1876131) (lf 846758097833033748) (lf 1876131) (lf 1876131)) (lf 3211569)) (node (node (lf 44531361882121) (lf 1144008871808172056) (lf 44531361882121) (lf 44531361882121)) (node (lf 117111478853765) (lf 950352989393338382) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 8781713118765142343716) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 1400995) (lf 86869740535838) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 7010501413119470108680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 1071961172301299760) (lf 62129722695729) (lf 62129722695729)) (lf 107213926793256)) (node (node (lf 130303739125925) (lf 8855220876281263800364) (lf 130303739125925) (lf 130303739125925)) (node (lf 2023641) (lf 846770192460890124) (lf 2023641) (lf 2023641)) (lf 70927023726655) (lf 116561319559252))) (node (node (node (lf 2885787659) (lf 900799098633388048) (lf 2885787659) (lf 2885787659)) (node (lf 33539064487979) (lf 954875276826345530) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 9445831925420820168724) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 12013707411) (lf 139646432886808) (lf 12013707411) (lf 12013707411)) (node (lf 1646665) (lf 122606686961702) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 7010564480006927826982) (lf 132507057823949) (lf 132507057823949)) (lf 3539327)) (node (node (lf 126455515504802) (lf 86869740879902) (lf 126455515504802) (lf 126455515504802)) (node (lf 53331750395921) (lf 801715503818473480) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153054011731804368) (lf 9445588747533616136242) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 918841537910636588)) (node (node (lf 61027123601455) (lf 1080958476085575724) (lf 61027123601455) (lf 61027123601455)) (node (lf 1777865) (lf 1062947375842476044) (lf 1777865) (lf 1777865)) (lf 70927023743073) (lf 79168461275152)))) (node (node (node (node (lf 1597587) (lf 774698303698042896) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 1144008871808827436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810525) (lf 7010510423617259749390) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 87420906365063) (lf 774706000279355416) (lf 87420906365063) (lf 87420906365063)) (node (lf 69823216705567) (lf 1080976069077368908) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577847527) (lf 846766893926055972) (lf 16577847527) (lf 16577847527)) (lf 3359067)) (node (node (lf 1269899) (lf 8322285592) (lf 1269899) (lf 1269899)) (node (lf 13893214411) (lf 130856849883184) (lf 13893214411) (lf 13893214411)) (node (lf 132507192090799) (lf 1098971775351783466) (lf 132507192090799) (lf 132507192090799)) (lf 107213926793240)) (node (node (lf 90068884532266470469812234) (lf 1144009971319816232) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1080978823360086160) (lf 8781587002582412951560) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114783987) (lf 9445804925813288452156) (lf 17114783987) (lf 17114783987)) (lf 13086703670))) (node (node (node (lf 1006706695) (lf 7822194185559232315408) (lf 1006706695) (lf 1006706695)) (node (lf 11216124826914660876304) (lf 7822338317239982850094) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1826975) (lf 6936714443421567451156) (lf 1826975) (lf 1826975)) (lf 3211559)) (node (node (lf 9346855575561) (lf 8321826840) (lf 9346855575561) (lf 9346855575561)) (node (lf 565315) (lf 1004417075240370184) (lf 565315) (lf 565315)) (node (lf 1080992019110461640) (lf 7674692301558441803812) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309929)) (node (node (lf 999903581552427150) (lf 7379472335485979164702) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1062970472298815690) (lf 936823494652559368) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1974385) (lf 1062947375842476080) (lf 1974385) (lf 1974385)) (lf 878296495940796446)) (node (node (lf 59926403964941) (lf 131948912312360) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834406036) (lf 846766893925957644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523833403) (lf 13087014970))) (node (node (node (lf 40134926082057) (lf 79173159141392) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852236821) (lf 954875276826345526) (lf 7852236821) (lf 7852236821)) (node (lf 1990891) (lf 7010564470111323176980) (lf 1990891) (lf 1990891)) (lf 3375413)) (node (node (lf 3288473609) (lf 918829986595848216) (lf 3288473609) (lf 3288473609)) (node (lf 7822338331541218279556) (lf 950352989795991572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 765703199339659302) (lf 1941613) (lf 1941613)) (lf 3375485)) (node (node (lf 6778331173) (lf 927828389891883038) (lf 6778331173) (lf 6778331173)) (node (lf 62127843434573) (lf 8781388844198808289288) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 1062963868517138480) (lf 62129454063665) (lf 62129454063665)) (lf 10939220008)) (node (node (lf 129753983303844) (lf 918828887084285996) (lf 129753983303844) (lf 129753983303844)) (node (lf 2023623) (lf 1098971775351734284) (lf 2023623) (lf 2023623)) (lf 115457138711701987074490430) (lf 8322285603))) (node (node (node (lf 11476885643) (lf 8855355968876922372112) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665770) (lf 131948912312378) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6778560549) (lf 7010510435711887654948) (lf 6778560549) (lf 6778560549)) (lf 3162431)) (node (node (lf 14295408787) (lf 6442926104) (lf 14295408787) (lf 14295408787)) (node (lf 57729796874249) (lf 122606955397162) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080994218402152652) (lf 7010609516003201613862) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 878288798419763216)) (node (node (lf 26940786663461) (lf 1144001175227432990) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843385361) (lf 936823494652854280) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 8560145037491505184828) (lf 16577896691) (lf 16577896691)) (lf 107213927219244)) (node (node (lf 61027123585067) (lf 7600959372857044434988) (lf 61027123585067) (lf 61027123585067)) (node (lf 1007643) (lf 1062952873400696844) (lf 1007643) (lf 1007643)) (lf 2105599) (lf 954842291477086224))))))
set_option maxRecDepth 524288 in
private def p21143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2265bf81e502c62d6411a818d0c15001e70b8b95169a2e1413c8b75000e083c1068b7f02c62d6459f81c31696030c044818d173612741228dbd0056079411d86570dba18746fe4245972a2d345c2827916ea055c1398b8b09a607640d3801302f502265bf8e17172a2d345c2827916ea001c1068b4b167e030c0b18b590056070c07582731716052c044816108f22e740ec881e81132dfc70b8b95169a2e1413c8b75000e08345a58b3f018601d40b18b590056070c1078b9f04e62e2c0f286350c6e1b7436b86570c3e08e4044853f1b7a152c19284d303b22e6c2408502800f385c5ca8b4d170a09e45ba8b7f03ca058c5ac814b16d609a40bf8007169608545cf849902de18f436d8633167e058c5ac817f169a2e140a581c30056058412b8dde800f2dfc0b18b5916d605fc5a68b851c2e2e5413481e50296010c0b6863d0c7e1b6c36e86330c0e37ec1228b3f005601d40b08449000d1906222814b0c82057c0b74e198356140228cc5d70a921462000c14b0c6e19040b0800102d9385e5a68b8502c62d6412782b51715385624e84c09c2712242834e1180fe1072707c45f0a013836264820100f2067207bc0f7048f05641234e0b905a20ac2fc882e9c13126c29a4e0782063816217812e9bbf11cc6ef8b9a9c070afc19882ce950f056454346878d4a1a1a700c48109fd37fe229845f0a0d13ae2a084ea85df0bbc0104df580f237d26fec075018602126fdc16316b237e60e18b3e969b05645a682469bef16c45d14df5829606b40cc4b4d82c62d6407b8b4d02b209242c18261174137c62b384be9bbf16b45d0405580aa05ea6e6c4a507c9372e01d8dcc8d7b1b5c35e4dbb81b22cfa5ccc6dd0c3905f6106804f034a11640be488583ee08da364c4d30a011b1624685008d871b5c36246b39bd208f223dc2bf08f60ebc167462f82a636ea307c60f0c5d13ae261849509d5059e0a9816689d713ac22686c30db61aca0b3c48702cd188624685a982a6059a028c05107c90b9616082e48983013c0bc43738c3a1b7432b424d82ea05dc00984590351067e248816582a605920b1c15302c6067c1b981ab049a059c00684c1174216a454381d703b62e145ba8277171513060a9824d02ce00e45a6800d04b2091c5c2424d967e0dcc0d5848d049a2dd45bf848717362e742ab84c108d615cc5cc802d00ee0cc46e584ec86e72dfc0a98165091a2e7431083728c1b183436448718db618f20b1c14f16ea054c0b1824d091a075c0b24163829e2dd40a981ab1bbe058a126c5a906e609345d0419f96fe054c0cf81ab1be20592310c1cb167d067e0a9819f091a05940b381db001a00e45c58b4d04be09446fa8ba08c1716b45cd419f8ae62e640a98b9d0b522e842608373049a2dd40cf816700462cfc03b833110e1067e2d48ba106e609345ba84c1173a11d42b98b9916fe121c5cd8557167e01dc1988509033d15ce0a9803d0926059a1b9cb9d16fe054c5b9816502c62e64227848700122e6c59f833d0aae0cc45058373110a370c2b944c18b522e845ce8b7f02a6130426184c7173e2dd41268b7302c62e6400581a5167e0cf410a833106e509360a981d51716094c12f8b85169a00e407b824d02cd16a65ce8153092205940b3800d004600f401c8b3f17322d342d4860b098e37da2d4c5a91739182e5ce84770662054c27686c70c16188404680771bef2dd40ea8b8b04a237d65438b848b5316a45bf4df381b20222302c6050c79182630486409be32cfc24681cb17390936229824c9bdf13fc268c4cf09a210722d4c5570ab22e6c2d48ba29bdb049c20e4deb846e37a631e86db0ca9379e32c86090d7a12b26efcb3f00162dfc0a981cb1bbe2e72302c6050d7212b26f2c6dd0c9505a60a981688a0b054c2824de3858200f424982e09bc30b0401e849305c5377e26981a69bbb054c243816486871b6c324433d8686101c19e4dcb811a36d63638db18d4a18826d7c3f3077f10bc1df4871833e21c43244dad8c3e36ae36b868490e318144384b7b82a6058a5b9c153007a372a5b8c6c515171b5c31b4a8989ba02040d34a878b060932442cb6b030e262243dc4d30a0d21c630d808c8d6f182435b844c8a1313b432486db0d8514161238249001a114c0b44373967e2d2c07580c3107502e628284510a1102de05b801301710dc6438837310f60dc41ad888490e32a1c43d887506be21c2543ca8715120d845454a8786f20db454345538aa62dc2548c15906ff0474126437386fe0dcc1b38a908aa7154c6d585431b5d2dc62a98dac90f721ec43f836510dd2da6020849702e1154e5b485530a8236d25b4cdb10a9236ca5b1cb6916c62dc40f78b7296d32dec5b481e916c92dee0fd81e716f50f4e1e983d1023e020420e4ddb80fa134c0d44dd9918603f44e9468d8da61a326ebc09f1ba52d6e0c3817f16b5375600a8009020604aa6e9c11b027137461078dcf89b214da1eac4d70a650c6e0918020862b0c6c1ea83149b9b0b041dc848f05c9372e249816889af135c26a841c8d27047408f802089671b8c34944b18966111425840838246020a6e4c6e30d51371e21d82eb063e0e0c1a8453b89b206a229cc53b08b214e26e2c07f034d370e10d817c9b83042407e81149b7f046c09d4dbd973e2e742a38b7e9b7700e40b44db981ee092a6dbc14b02c1) (ReplayFast.packedGroup 6 0x5c20b7c14d02dd06760a7819c8333053c0cc42cb857e0b2a166c2bf05990b3e15f82ce876b0e8c1da44338866110a2edc4370bb504de21c81368bbb10dc2ee45d9886e17622f0c4370bc10d2621a83488cfb1a0c33e46678d06199a200c6b108010f3e35883ce8c2b1b5c30a444d8dba113231ac6dd0c69191e36986468cc71b64331457d8dc615f234ec6e30d39198637186608d3f1bb434f46758dda19d2340c6810d991a8634086c08d131a0434446278d4a189a30bc6a50c2d189636d86248afb1b542be444d8d6a1132200c6a308011a7e34f84008d3b1a8420043cf8d3a0f3a457c433115d177e00c824a87770fcc21683ba894b10dc2ef447b874e1292017c02f08f537ee0aa8e149bf3053c70644c182aa13024c8c43f1321374e21f8dd29bb7055c6ed4dd18942374229dc1570a750b7616082dc85c70b041714589875616226e2c1571b8905ee0aa817a8343055c0d0417982aa05e20bbc15502ed05d60aa817487830e9c1e043bd874e0ef216fc2c105bd0b8616082e086a310ec1a842f585860bd20d4c1570351068e0ab81a2834f055c0d341a582ae06921a9c43b06a50d3e21d834e86ab10ec1aa435788760d5a2f7c43d0bdd179e21e85e68bd710f42f54b5982c62d62125c159049509260ac82489b7305646dc413f887e04fa09cc43f027104ee21f813a8bd310f42f445ed887a17b25b5c59f16d52a260ab8a889bef00dc19d4141887e05026dfc43f1b7d37d617683e49be310c40954ddf802a040a6ebc4bd0b6d04f621f813c9b9b10bc080812a8d8710ec17583e4860b0c141f246858d861a126e4c6970dcd36f624384be813f026c04f80209b770c0c037468b8db21a2a6d7c35b14111bae37684370dd6176a63fc2431a752d2e2df84370532165c2ed468d887e0bac1c58b4a87670e8c1d9430185d20c02315c68d0c551a5e35886968d1f1bb43474271854609c25b1c05f16c52e8e34a86ce974316dc5b5860a87770e9c1dd4449874e1122368c6d30da112d62ce84b50b6d2e7e67b8d0f04ae31fa5cec3e50b6e12f417a4b9b80ae0c62138c16b04e1194e3698652972b0c0c1f24995874e36ba4c9c26f131f0a0433586778dc619da4c6c5bb0c8119a63768668930b14b44c1469b8dda1a6c1e749838b3e16842344981887a2e1415783e30bd10efe1d383be8d231b4c34849299a4a079c69e48af87da0dec221481f893a12fa336c0ab004101c64c78983115e01c44ca8149028a207c494843f023619b414982a3027a02944c0466d80e226544c688af132616ec4c181090b2e10dc2ed86f10db219b4137824313092dfe12e8cba931b263c03889950bea264a3abc26f0eab1b6433646298d561b6431446378b3a166423443b1887a18da038c5ff0b3610f41d888af00e216dc1ec898f028a24a431bc2af0bd2106c09d4071915e16d40388b7f131d01c64c285ff0b360ec43aa8757055e01c44c689930516163431b4b85887a0abc6df4b7f828a24a25bac5c30b8211a25b5c3ab0b8216225a6c2011a9d2d2e053835087770b441dd498b88620e1c18f833a931312042804987874e0eea357c6b10d5d01c61d3843d0bd217b420485c30b82126c1dd848508d101be037800900e1182e25c860a8c7f126c2408df08c5b14b429784688763263c31f82930762265431686e18bfe0af231fc63f12520ec44ca859b087a18b43aa85ff055e26142f485811326260c124828b0486359a28ec51d0a4211a21d8c9930b1626145a5898d131e17d42df84290762173e14585ce8763162c4c28b4b131a263c2fa83e908520e8c2df84370c5a1b8437386e30d621aa4377869708860ed41d880fb130e24a43208982930f0d6421f811b025a101c218898906ee0b241ae881f130e262c05382eb06a12d2e316898f115e10bc0a28929167f046c0974991821e375a339c6830ce51a5637686ea8cff12f42bc464b8b560af2320c4370b2e0a942ed462d8c5a10fc320462d8c5a1906494863f131d18b6320898d085e264c2c7858b0eaa046c32583e3021a092c4c18985131e090c316867f132a17d414c82bb1aed19fe12189930b1e1d543ab85ff0bda135c290852f132226042fc8655852a35da325c58b1b7e263c316c29313260a1c2198425055e26144c189950b7a17d42cb862d0b9d192637186e08c83264c4c282870b1618da31fc145115d18de4c78637115d18f634a85cf0db21b9231bc3e908520e8c07e83b50d2e1ac433289830c63090c132462d8bb6187637086e30ddd18466e486e08c17166c21e84b508d2170c28e85e689af0e9c2c884d708d1181e358863082c316ec2e7403180620582252c3f3085e0ef2224c42d05a20ef21bfc0610c7a1b6c30842a988de12b2122ca870b06007c234405582aa129402a419b8b3a3732044c45f08c60dfa000c16316b22dfc6fc8000800f1ac43164001800236ec5bf4001800e2dfc70b8b9503ca2d345c2816316b2052c0448b4b00022dac10d820d173e2dd4264819b0c961b7432b8235047606342a78df717350006134817f046a196436b8641000102265bf8e17172a07945a68b8502c62d640a5808916d609a40bf8043046a37a40b64089969a2e140b18b5901122e8c12b85ab174102260038b7f1c2e2e540f28b4d170a058c5ac82571742022432a86db0c9219fc6fa8b75041e2e7c2eb81350551)) (q (ReplayFast.packedGroup 6 0x26ac4978145116909b621d843f00fa013c05d426b84da0f341354f1d87ee01b278dc07d041a069278cc02d059636b40434f17804e36da5b8c4791e2a2dc42764eb9892a3ae218cc07706313ae62398eb91e2938f626684a10ad60d3471e4f15805636da18cc4c903da08e418c819c9bd3010c6f44f13842a06926f4c49703e208e46f481709e23111422584ec9e1f01dc0f3819c9e1b0aac75245dd8a2e1772785c4cd09fd3c2607383a09e0f011c499430b8616121401b82e29e0b120424485b681eb0fb41b1843280f703d403d80209e070fb4212843289d711b42754e158b7e3852713c3690a1a0f142ec83c7079610cc7138348878b1bcc37a86910d5e0d241e284329e030fb41bd86ea9dff2f9464f81d11a993bf601b848506160b82773c4d3091a075c2814e619cc22aca771c7f7028e2282692c1d71db9338636886ac96cb055c0aa81591dc6349467081ef1a292d3e5b2818d030e06445a74b659dce063c0c18b649dcf3b9c5a94efb995e07345f84d23995a07345f74bf38a4e0e642bc4933806601b20dac933036a348c0e68bd4836b06d40db8bf29267322465881bb17791f2e0c18187193d1f1e45e814512650d961b28efb0f960dd43e34efb86f60dbc3e643658fba1f241b287d29df3083c0bb4eaf8eda090c3b84e6b9cd63abc0a4814510213bde1078eea8ccf1a6433382669deb2f2c66c81cb19593bce12b8c769de332bc5e681cb19b53bbe54484d91ddb371420e4eeb89b2068a774c1b318f13b9e0c48c7a9dcb3b947738d3f035a32da773c1b303723272772cd271a2a07146444ee39dc607a40fd8ce89dc734f40f38cf69dc33b845de81ad17c53b860db81b119393b7e5ea8d150386322276ec48d02c9110e25084429db73b6c1bb838112213b6e40183750ff53b662f585ed0b422dd276bc11b1b9a264404f82b51d813b5621184329da70abc04f4ed188460dd42194ecf8af20d342b84ecd807200f41de4ecb88ba118429b4ec9885e261a763c42f0259161e09f841907c20d5a2c2c2490b0e16142f4466d82421b8c6df811b027a0404087866c86470f84087835106460082224c3f308913b163008ec3855e0af2099c42f020204ca04fc121013d3b063498e04813f027c18dc121027e04f4087831a9307260c2f64ebf813a028401041298252102c0994ebd96ea26162f489850bd53aee05380ec9d7312bc75bc6a10c753ad61b486ea9d67029404d853a9d6316fc3754eaf9146051c3fc41218242043409d469784a609ba318c3b50d2e18c26f3cde704793ab647a824312053aae25780610c2e1afa754c34d07393a9e20b85ea96b7043c5ad4ea5814a04f2751c2ab014a04fa750c3d707b20ec274fc1e31bb6077270ec40b08120abc70e8e9d855e17a274dc5bd09c2174274cc0af02793a5e08e82469d2b090c14b828b1acd3a4e08e812c9037052440d4e918342069c10a85c30bdd3a3e1da869704c93a365f781b71a3d3a2e1218e849d13139c2e84e878d2e3972742c295032e3492741c1451501322e6458e851d06345c0e68bd29d0b06b40e181c117ad3a0e0da81b717c9322e6458c9f177606ec6434c8b9d062ee40e38c8a9d0706c40d78bbe9d0306b40e18bde9cff03cc0884ddf8012377a73ec0391cf712440b44e79924225e40a188949cef002c00c81029ceb0e242bb4e738eaa1bc45a54427884e0ed2738c421076918c614486309cd3247473489749cc324940a2897c96ff39847388b7f1add39c61298257198d398666e8e611b4139be0a488988dd71bac2194e6d91e2254c0a1885a9cd7258447f814310cd19ce33986989cd3050c4484e678d5e10ca732c5831b71398e37285d2833301e40f581989cc3093c6be4e5f886204ba37bc6730ded1a5e34b86649cbb0a2c3184de58d2a2d2a23dc5970eae1bc218ccde50cad0bae175838906310b5e16b810108f5396e30684ec9cb314a42f646eb8dd61a9a72bc3f7097a0c4272ac22d0a1e15920bec07d02f9394e1a6839e9ca3136410781a48d8b134c3624e4f86ee0df44fe4e4d858a1072725c527069d39262c685ce9c8f0ab429885ec9c8b126c5ba4e4387c6050270ac29d1c2939062448e3f899a11a22e7c5bd0b9d38f610d85369c7736b41654e399c72233c1f78a0e9c730fac1f488d09c6f122c17046e98b7a1a7a33ec2810cfa1ba271ac2eb069d373e10a8dce9c67149c2f34e3185d21b5a1d9c42107d20dbc16483b29c5f00ec1714e2d815602b40104443809e110a715c59b0bcd38a62cb85da85cb124c1724e278d221ab2712c2eb0739388e1ac80f09c430f7c1ab4e1f821204521e7c4370212165c1e786f50bb138761f1813a8db710a407e86da9c37105c1a042d587e6164416a89869c2f01140344e158a1e1772706c3fd0bb1380e17583509b870c8419d4dc1806e0b7a5b4c4890a010ece1d984b30d5210ca5adc10d0041176e2dd85da8ddb13842b146e382361b76217812a8db716341da46d989b2069a36bc31d06911b5601d82e08da7143c15184a4866b0cd420e46cd8c7236c404746c1806600dc1de46b580960f9216cc2d9130d135e2c784d684e3165c138460b8bfa182a122c1590489146624a85188d630fac6e0403188fe00c2126c157049905f60ab817c8d4b11dc70146a3830a2d6a341c18916d105b60a6816c888705546e14171829a) (q (ReplayFast.packedGroup 6 0x18f27d4c01f0022040a1dcc3b91f513ec624485929f5f16ec2e84fad9f5624942fc89269f5717dc2fa89229f532da41a04f8986ba3e22726c3a91c993e9e21285d09f4b10940b04353891e0d0218fc31f06a53e4630885d0877b16f42718f9085b70b6c1de4743863e1d0a71ac43109fa078c249834087070c7c1c18e349c970c7c1c28e4a894b108c2524fa396d614722cfc59f0bd13e8610881dc8d031a043224ce180722dea2b2cce10ac9081e0c282069f3f00e41534f9d89f6078a7cdc22104463e66027817a9f2f122c24489868c57045431583009f2b11642804dc589a637126fbc4290c791a4e21884191bee1a4a7c9c419025d3e4614685d09d1310a4744402181da03c404e804500413e3e1c980f08803100433d4f8d863e0e1c19f4e3189ce13844f3435b86b638c2177c2d107e60bbc031831286970d2c1f242dd89160b727c5c52b06a53e261e586d685df0b0c1774e8981fa18f21bfc42b1d1105360a6804106fd3e1e204841b026119f633e85ce8337066c0bd4f6b889e3daa7a7c46508c20b147a74b6d88ba0b0c23082c516d93e161568e5885cb00f417242df85be00ec0944f83807216a2116c895045a293a7c0c2111bb53dfe01c80ee9efb114422985c49e7f3cfc39846c182ea05dc029819a85c30c2436082e09ef702040d44f7989a6069a7bbc15302ae07727bac29101713dce7b9829f052e29ba7b9ca83054a295a7b8cf59123d3dbe08c85bd05093db626984fe9ed7116427f486190c20a7c15288549ed301140334f678b7a16ec5424f6588a6117c27f46e9851623fa21cc4390dd1129618e835d0a2e0f142524f6389a6068a7b0c149101d3d7e1ae8ed481df12340b440a3814603ba4cac57306290a9e24885a885370a6c14f82a7146d0a6e541829b149d0f06217899507813d762c28d769eb710bc20e4f598286224a7abc07d04493d5614881289c670a440f146018c0238ca7a9c14710093a262de8e8889e713cc2344bf397e615c27a8c14911493a261468e889e1f14ac1124ef9918a051449d4ea5829222823a1c3890e8538960538dd29b4f0abc053813c9b4b052442e4d6b862e389418a4d5b8b761baa1e0cde307811b2e0cb8282889b11343654c719b4e31c41d78da484eb03fc0808020823f047c097427384e634c46b982771b0109ce13a8d2b04e6349a13ac27904ea35aa333c2c307520f92213c667084d34d65f783af175d346e68d81cb036234d268dcd5b037e346a74dc409083604aa5d1cd471aa20ebc62b435f86f20dd41af88828ea31bbc33b82808e8714ac71a46e982321ba23a0c7410e8600823a7c74f0ea200822b1cba30ac5380e1c58e0296e307445b84de9830e37a2713c5f71c4d3a462158e9a9ccf01f4748417382aa05ca369c1b11e1d15f62cb86d2874b0e942be43ff88420ffa6e1c4a11df11b6e0238e7e8d4b10c46e1414b87d61b6a018c14b0061168601686a48b3f16842cf8b750a3a17aa1a4c36305d20d226cdc11b1d492cc608d8f0c8fd70a440f047cf87de0fac3eb47778eee1e143e784e50fd52c8e5918af104ae2cc2641c46108aa320c280833b85820b142188393067518f62c6863c9b13399c373463d8c7a0ed23e6cd891b360cc4601478187ea3b223bbc77709c2139c3c047778f9a138c3bb4c838862320a7a7c5c508393d362df85bb0f85320e16082c506812e061c8833a96db14d41ab4b4f969e1c3c0a18730969f05140a386fc8d472d3c5c086a31906062c5b64f4b87520b0c2d785a307c93d2616282c31c953d06008801700da33c61ca806697032d3c5c08ca7030233c272bc2c10586395a3f6c7ed1e813d1e1fa842f07793d161fa83bc9e870ea400f82c3002e04441f247ed8bee17e429f85f108d21fb42cd8737029205143898751055e046c2f6813d1e1a029c7654f4188d2004400f8017049616a43b3817b0f523d043ca816b045633a412187be9e8314fc2f88011003e007400b87e50be61fa415687bf057a090c14885011e6a3b943bf4c4b98aa30f40bf8c4a9e7f1d2c0a1870e8ddb17f471545e79e1613fc26785e687ff0fa4219427f86f21bb213ec27f07fe09f279ec49b09aa11a2789c07d09b23c4a79dc145028e1fca405c14910153ce64a388d5162b051450c4abd957a2c5255dc5250a3e11a2341c68310392186436829710c11a0e0a488ac829b05343414ab7956e2aea79bceb709593cd60ab81a708c20082799c49d02ed2bb6243803502d12bae30b8638863306c418c4ac1866227f255ecabd03162baa55bcab71582062c5764ab7831a2ada771c4a102f52c667718e6c82e711740b9802095772b9c55d818f16313cc624e817a9e5f1274796c04902f53c96263819c956f064455b4b2f894205da58fc04f02e92c5e52985f50be6292a57dc4c309d92be65758b1502fe2be257bc04902f12b76024817495b712740bc42a195b624dc15089a895b70a9c151892c840b2b7456d81f704092b6e56d8b1695bb2b7459781f5163d2b666d8808484db0834136420780823c92102c1e5040e081456c826d15ed2b6e0f281f903e62b6c1368afa82df21c40b74f2b89920672794c54b092a12ba793c49b087610f426685670a653c9624c817089eb13d42344f2380fa14ea790c35d104d202678f8931113a05244044f1f9e3e05140a387f09e3f22ec0a1882a879b) (ReplayFast.packedGroup 6 0x3a9c33689eb0bea23540a485f513d217d403881090f0a19c436b88448f0b09c44ec46d78bea17dc50e80070f0626440ba87851dae284c358807100ae017c36b8a0293d719b403889eb0f121e1c4ed88d702d627ec14a824304d619ac2598149108e3b5c50a814b143d19b676a8c6300e217d415589e90f0a1e0c46a89f90b2e0424121826f1b3619b433888451426001c02c86b09dab318c2fa89e9053227e2631c2ab11ae366c6314ea793ca38c650d8e31053227d2718ca19143638c44a1843f13ca23440848a1b0b2e1dfc3be807113ea090c145826f0cd612cc0a58a0f074e0fd476b88411d0e2754360816b045233dc15a8cea99ef04841238cf69d0f0aac3364e3193ca23440848597054a28642dd89f51327090c08c828b1325388608c898f931e09aa09fc13f027a0f8c20d8e9c82ef05dc58f817508ba002418d4e0d8486380e14a8cf69b5f05144a34da582922112631c149108d2e864a3814511a929ce50b8145128929c6743814a940328041b18dae940328041ae89fc9293235c321c1451291189e24085670a01025e04b86270c851a16023806689d31a142744a6b806e38da534c32d10dd29960948e9b057617a2531c59b174129762cd85fd0dda16da0c9c16b0325296608d8df094570ea47a749e79c1a0d22029c053022125567538e2091e7145c2f0485d8a6217aa3d6c1cb171d1eae2c785910c590ece47982b712aa051453542b791e61eac3d68a6b056e0ecc2f88a710bea29cc4c08aeb0b82170c6d28dbf07c60f6477f811b1662027c0538dcd0a6e1a36227849b0b2616da1d9c8f314d636941d982b71dfe23cc53583ef0236397c0538e0514c62994534842306ba10cc53886a90966052a1d9c2b714d6046c47987ab0f5a0a1c52c8a710b7a052442e809f1b9a29a407e8fb2856f23cc5358da5055e29cc5358ed5023629ac15582af14e63bb415b8e0514d2298c52c85bf14560a4c3ff8a65167e04a420380fb0d1a0ecc52e47ff88460d7463142b794c629642df8a2b05223dd415b8a7113ce17d4718837f0ffe065c69c86df14ba3f5c5448f891c062992776c2af14e629642df8a6b02361eac3d68eed10ba020c72f8df114d20a1c07d8a710bea3eca776ca6b029223ca76ac5f514e1399e2188fe49c870a7428b85bf0bc136b62188f93068135b62fb85f3138135662388fc08c0b18140b84141856202bc2f7841708360d5c1f08140841308a4104420d809e08340ba4cb19512134c7764ba7852e19f259cc96304862552508cdad0119265606380c11671223e17e8f18911b0cc478c488b837e321a444c44f1f2921961f282f58606012c17a4859968a034c5d3484d8be6293236bc395097a265435146cf88f2074478a451b83e6146a13fc50d06da16ec13f86cf07971a3c34a86d70796176241fc4e709c2284240ac2ab05791b2e37786770d951ffe1f6836f06fe1c363088ed48e171c2c40a87ff028a2222385c8590ffe042443282430e16223c14c859704de1d543788b4b111217d4446470b90ca216408d82430e1a1c2c5c282af111a0f641f1810d1dfe222412385ff0bd217b470e85c1025e0a4441f8e671d0a21347c2862d11163c1427185f91af51d46121875116951b2e2de828d0d9531ae15a82bb1ab1318e28b831d078a1772376c60b0b821bb233ec5bd04860a2c33e4c5d843a15da61ece430bdd2bae2cd85ec8d4b08346fd42e3890a0b8a328c3d904b5097e27d833c84b701540bd805307c909460eb8aec849f094412d865104ba093c63142518d4a0944662825919610946128825f19711a9661e8c3f04a6311a328c25b18ba095c635425b84c2096c12a8d6c8c8b004c00580668a8b151c57d44498a8a2bea187c30f00dd0bbe0148aeb00c10b5e322865102e200140ce407b81e203b4097812900ca018c03d42d187220b5c22482d10d4a03fc17782749fcb0a4459f4e9985563a627f1c6951c293f862cb810b02320a242df8243132535ae7ed8d6b07413f7e7ef8fe11892094465d4fe184b6093c6324fdf998e31b412a8d6e9fbb2e4c17e8d8a85db0bb418b4fdb87ee0e82575caeb0061028e1c580a28037007400d80131d81368e31081e116f51b9e37386af07fd33366ac8d11030e06140bf8da3172e33347ecc03502cd3f5e03e81a0826f160c124409b8232042c14b8136810710bc1d3843f0236264459f8b311be209d4148809b0642020c7e4841c9fab00fc01280bf00c13f4e7e981e31f0207727e9c0390c4216a40f08451198701f410881a8839b07346614f5783463d5c0d34fd189b6069a726c43f02363932104c16b04113e2634a868f0a2e3e242ec4fcf9e8a164a7e6c18d1e293f2e02181f102e13ed6024806c9dff046c09e41cd9f6a07340e081c317fd07367da8bed039a3bfa7dac1cf03a207145f24cc399863ed45dd81d31dfd3ed60e48fb4998732a45e381c719853f2626d81a29f8f0e9c1d585929f8b0034004824b08b605ea0eac00d001607540d3845f04953f0e012846d06623f0617e82ca9f7f075c07744dd89ba06924e8c0a713a13ef621285f907790b662c883f505b139c61f48e709ef713747bd4b9d896a2e72780c5f71e013b060998ec0864704341914f858b3617fc7c24e219c4217b27d5cfab124d3eee27b85789f7312442c94fb783c218840ee4fb583962efa7d9c42507d2)))) (q (q (ReplayFast.packedGroup 6 0xaac46c83ef055e28bc51085bf0f1a1e2c31e842505163a24513811b13223b046e680830522288c4e583230c220dfa31ec2ab14590c8e3c6878b08663d7c1ac8323144918c66a981871a15179608d8e5e84ef2d540c28c7c836b046c155829302ee09dc2ed8597036a373451d88e7133a291c144824314ba057407e878304c506d613b82ab14760ad45bd827702360aac0bb8e05036a239c4ce8a470512057407e8c3e836b046c7028b7b055605dc73b80f70342090c0da45db85560abc52a4277856a046c15582af052605dc72f8e0504ee176c2f28a3c8bb7165c2ed86ef0966109c46d814b1469109e2cb85db0dde19241bf869111bd09de13b828d0bca17d44718a451482266c0ae83eb01fa163421345e5949223a421483eb01fa16343184277947a17d451b4177849e05dc13b8293055e0aac4ed88c30d222732191ce25014e0c8a13bc17713f2048c3b5809f04ee17fc4228e1d139a16f44ea842511860fbc127811b1b9a2cfc4e98dd9050e18f213bc2770ede276a091c43f014a3c3475181e9082a048c1ec83e304b6116425081a7044509de46189db139a093c34841e9814a3c3410f822502461b620bbc9f900e207943b9817703d227ec2ff816b19da0aec09081e5143209dc09e8c1f024607ac0d08ce484ef05ac0f280a71fae339413b81ed0bca3434125845b13d127ee0f485ff05460a544fd41e980e21dcc4fc81e502ee05ac1278d11052a0a8c4fd824f1a22079409f8fd719ce07a4679477380e20a4c15787731433093c46389fb021209c43aa86f11c5223523b9c8d500e205ac0f28a19056a1dca50cc99102e927e60388a1902ae05544fc816b0ed20294155821e943317fc3c3871d0212093c3b88b4b0de22cc43aa82710ed127e60aa8159049e3abc67e49e988be14f24ecc2990d23165c53844a5854612921adc6f30d220d6a4a3c39101d923564f4884591aa211458a8946908b286446a824f0292046c4228f0d13b229cc50f82af024227e414a8247048617fc6bb4a7382363c344ec88d5049e165c15189f914e32d2c531c6f10eaa2976084824304dd28561fa83be93af0ac46cd49cf9d9a39ea41cce4f10760dbc41c493f8216264a421c5791c8215da405c10904e11e0e330866a8edf0a8c14c89cc8c870514467460b9e76202c44f452f828a234a296c0291ab112ee25d8fba8a43163407e8a7089af166c5758e450bd1093e321859b0be2093c15685e90836135c50c88d5162a251c7868da489af190c2f8859b049e0ab42f485c10836104c575852d0a5e16147c284d70a421e0c3f685f908aa23444f282430c16250c14b8d3d0ab215746b986271ae1182e0388f0d108208cc0388f0d1082016429782ad087a3a1c5c28121027a283c3288e2d01fa2ddc01980351895148650b88d314e62cc40a4884289af190c12789f513f217e47c289f687cf33ac61181fd1a2d0ec620d813a849f190c03885f1049e135c7508f391d420ec446388c5113e16f414a8243051605ac71043b187ea0ec44f289f5141e05ac14a8243029619cc13543b187ea3a8450a858d07ee0f9c0a283b100be24fa26bc3f507ee0f9c32180710be227544ec88c3139e274c02f858d0761093e12786430b3601c42f88a130ede1dac4ea876913b2275c4e588c3139a297426b8e9d028a24e226bc52111861da43b5859b087a102420d85c10c1616dc2c584d713a637645384a5d8516090c7158aeb0dda29742e082b5033e09243b987cb1ad1284e21e8b2f0d8227ce2098e2a8edf1dbc3218071056a0abc4f989e5143227d40b5877293e73be4038816b13e6280e4638145127927ce5d0877384860a2c67a824901ee14142c18c4d18fa0984684476f849e190c03885f10b0a1dbc4f28b6b13e91dbe2c2859b0bd2170420d840915d610f43b787730ee227dc46385210c16147453183ef09ae12442c58a0313e509de0b5829519ca09dc67f476f94263abc12185850b3617a42e0841b08122bac21e876e942716142cd85e90b82106c2048aeb087a2d942f2876f876623143b785210c16147453183ef09ae12442c589e314071a8c02b83b08bcb05ac701424f8c8610f40388c630456284c20985c11f92092412785af0d82179450185f913d227e45b5c16b1c19287620d8409025d179615a8cde849f190c50985c104923f242098c63087a17c42f28aeb056a337c360817507ea00246ef8b7b049d17963c186431426170412485c30812318c2cd80710be22cbc2f28a1d0b6e126c3f68487090a261c5b585f913d227e40b58295173d2dae4f28a0f143227d40b5858d052a343a50ec64300e208ac2f88ea1140617e45d047838efa17e43c14a1398c614fc321859b00e217c471585e9165e3bac15a8cdf08a6116c1d5845f02ca14dc5098245048e005400680f9143a3c742da86a2943b16dc36184be9427337c229816500e208ac3218b6b0b1616b42c786a31c72015c50989e5143a27d2509c6430be217e446a83b11425337e038822b0492280c2fc89e913f228760b58a1c98c727542fc89d8943b337c675827719d11cf638e81450e7928560a28940940709244fa89e5048605ac67443b181fa166c0a28e710d32183c3588115020a0ec449d49eb823a1e1601981028daf01bc351466d828a2312321cea70c86235c2fa88d48c873a9c33686431d4e19b42fa8dae8cdb) (q (ReplayFast.packedGroup 6 0x1184232801f08ce0b0c22e8455002e1cc42ff83c3055e3a74125836507ee1b641b387dd0fda019c3d4845d002e1d9c0bd805916de2e5c1348b8686cf0fdc1608011058612f4342831686cb024405e810704ca0f0c15787a90e62004400e801700d21f241b3805b03fa02d43ca8093052a2d220fecf850e41041e1328091020e02f4230846503fa17141b28427083e393479f44278e62024405e8f3f0516393421787a90fae1f3c121858d01fa3a3a1e1c0bd1e7d0d9605e836b0bea2d3c0a487170dce3934217872e83fb1f9404881490e6d041e39c81490fd102460488465003e041c37e870f0e2a092c3838701048607f42ff846108ca119c00e845d08aa005c1578eff016a3e1438882bd0fda0a446a182310e0907f60a286fe820f024408387e900221184232801f003a115412587b50b52090c0fe81a70f12320c2838ee483fb1ce4008801f1eaa0a44703814502361d4a083c01108c2007422a8107035207f414885a903b907f608380f50bfe004422e8455002e0f0c0bc816903fa1cb415e806d055e0d921e1c46101ea1154283801d020e06a40088465003e117400b824b02d207f439682b502f201b421383c306c9109e00b801100da11740bc87250f1a1e845b1875c8787090c772817686cb166c21e8f430b6a1a8c38d873b028a1d9a0fec46108aa141c2cd85ff087a0b040088465003e119c22e85370eee17b41578f4307ea0fdc081859306ca0e5c6d48c710fda1f62083c0f50b3617fc21e82c10022007c22e8455002e3e141568b310bce0af4148877702d204447a1817b1e3a3d2c1fa83f70b6a040c1b283970d4631c43b240f58bfe0cec07a8ecb055a320c14882bc81eb17fc7158c8308360a4472f40bb85820b142188b808123004400f801d002e02ec07a80910e0e1d04598878c812302ec07a8091020e07f437f81b5087e0a641d4845d1b7e0f8c1e186030ca21c4c38085f519990f0e05d80f50122041c0fe829908c21194233845d08aa109c38841fd8532165c1f785bf04ca1184232846708ba11541e181fd16621e5c213c7ed0d2107f6230846508ce117422a874d03fa10943b143c38532165c2df8011003e007400b833b07861d1c1ae84230dd617d43a743c38676180c14c81b516620af43cc829102ee17d421341fd8fda3ad2083c0f501761c3c3a58b310f2903d604880f5028a165c083829f0b7e264c3f240f5828a1ea2048c0bb0dfa1c8c392809116621c5a048c7310b7e099408c8737084a17d44c686ef0dea1abc30380f501361ca404881fd128e1caa0fec435063a0f0c7af40bb8baa0994230845d03ca14f43c180bb0a2e0794232801f08ba005c125872502f207f41218cf883fb05ac38d40bb8baa117423081e50a7a00741328517053a005c3bd80bb08c200740f281a908ba005c0bc82b3186e34340fe8d328ef70a743bd87a9053a16fc3d885f50ffe1e8c7338c828f071bf414e82650e0e1dee2cb8a631c8518f631e8ca1191a06c45e04773824a37b234ec36b0dcd0f0e1e1869c8ed717fc57547638022007c00e80170e9d1d263f686e68e5b0e5472b4721873e0002132c7a504ca1f440088465003e117422a80170e5a040c07e83eb0faa164c2c6814b0d32183c3b1817b0b52387c6278181188d09963e982650e5a10bc0a28b3f0e9109963d287bb04860b043ea85bd003e119412582870fa610940088461003a1154148842f0f021dec0d381691e8a162c07d82651dca198c26f8e628db3104c20683e480cb0194078463d8c7a070c0db8d188c7b2f9c0d68bd889e7134c78d437f89f213ca131c4c70da506d636c826306460aac1578293036a0ecc51c8a530bea1a4447241b584c606d4155837f0c7a2122373c4250dce39221bfc2630db217e40da82ab055e0a4c1bf85f9084a23a446d87f50b7e38a42cb828b07021bbc78086eb0c920fa42e78e9111c2162c390437f84c606d4155876b04c606d415582af05261a441bf476b8292212a390c8df0776237236cc1b505562934428814911cd19860a4870a8c230a9c2db45db819a2d1a191c26306460aac47382ab036a0c8c0a48850864706d415582af0526176c424885310960c8c3fa45db8556176c30885f50c060ad415582930c7a38a40a486ef0c920a2c7d2858b048616346b788e101ee285231ec14911b1184615782ab029223a22edc14911b50dfe0a48852864717d434842638556238c1558a371452090c1578a4f0b2e06d44278293087e297433586710236198400382b5133601643588a45074e0fd42178a4d0d8204b414580fb01ee098c69d817f19e906d615582af052606d4191837f14521e4c51b8795149e165c52e866b0966052c76b8a4486ff06d41558a4c86470aac47181b585560abc149832306fe10940da88db11d21c8c39085bd04860a2c2fa8e290dde19dc324827d1c9217440ca88e109be020c3f58427118506d615782ab06fe176c30885f914a60ad40da4611855e0aac2ed837f147a0a2c2de879d0f360fbc7448ed71491176e191837f0bea0a4c71486f50d5e1bbc25985970b760fbc21286eb06b20aac0a58691146a1e443c780831d7628c47af8a3286ff0aac47382af05562954155832306fe0a4c3488a3a86ff0ad415581b50bb617dc52841b5864606d47aa8fd301da374c07483951e0d0c8e15582af145e0c8c2fa8a2c8647) (ReplayFast.packedGroup 6 0xf445b98b05062e0bf417186ff1efe2c3c0ef8ade85c72c145638afd08221014585834103962b020efcab9001e2b845b98b0505fa2bf40c883a7075e26c20adc4971f95003e00787210e25003e57e8ab9004e1c5c0d5818b0e4a18cc31d863510e21a8432b815b160e038c0078b0d0aa2081c11c8af503ca3ccc584847305fe3ca2007cab902b62c1c013818b0e4a18ec350800f0e5a2c22007cab902b62c1c071802703161c9431c8617074e126c38483a902aa003c57a804100c20bdc17d82e31609056e55c802703161c9431a86570e2e056c39d872916121cc424d873715ae032439a8af502aa0ea40ef473596121c5c0d581f104721cd458585590e811cd6584849b0e691cde55c873b0e522c24398856d05ee009c0c587250c7236c438b81ab069a0e7c1cb80bd064a023c563473195721cec3948b0905ee009c0c587250c6621c458682070e622bd4064849d15ae1cbc39b854716151cee55c802703161c9431c86170e2e056c3888ad7158e077c06a806100822bd439d8e3d16122c343a3873796122ae439b8b0c8e8f153c3a0c5b116211cee57e87170356056c56381df1c7a2c342a58eb88e531c5c0ad872903bd1ce6030800501091cde013818b0e4a18d432b863310e21c5c0d58207110a2bd458182171e651cd61d481590b5a2c0412b8b0e8e131c2438b4731804e062c39286350cae18cc43887170356081c57a849d0e5e2c2c2a3823903ca07e42608ad68e5f12042b784be840f07cc103472d83161cae2af82ff09611ca61d382f705fa2c1419b82dc8e4b1c5c0d58db708fa11cc58785ad16111c8e24d83a88e430e9c1d687848e2f2bf438b81c3158d1c5e57e824f162216c4584818d00e10ea61d583a9090238fa38ac1dd00e11c4e20a840502551c4601f80c900c11c3e78884ac8e13056c0ef4203882a1014097416d8086080c0b647079732021a0e9c1af17fd06ee0dd81d317a606f45f241d383a606fc68b41bb97da34740dd8d4c8e0b1c140e181cb03623252382c705178e06b45ee4705836607145dc47018386072c57746ff89123f1a29ac44f08a214d237ec3a71eb51b6669a8be884ff17cc13f413f852e3f82051c2af027d018e03180a28d8b070c7e642d181760b4203cc1b300f11a460eb86c48c4f1334313467f806a3ed2333c2130a7519465b680688c5700d415344dd83b23712040c08109b90b6621682d88bdf3d2403445e380d22e721f8c3f10c5517662fa8fa489d310a47244465871e180c33f444598a206dc5d7443588f236da03cc1eb00f23c921fdc25504b2337216dc42d05b507a60c38cd5178a1194669418383d2060c6528187199d060e0c1817f1ab907a66898cef031a3202056c15702420ff479a81a1002e02b418d413b887e10741ee813a814b296437180a481cb134c70940a5886a0a4415a83fd034e068426c8225015e134c0f48fd105760fec07283cb151202941ce8445083e13a462580fd0e1617641308bbd01ba32722eccd4119f605fc65c44e989d2096412a80fd19b22f2c77a832f140d13a6233815d04ae093c63b4467989230ec5d58c4508cb072c1274445888a119463982571885119612c825519a111166258d7904c232d221ac291056a0ff40d3842788be11442c9441f9db6200448e8379121d0ff60ab800b003a01f418d43fb879e06840d382ab08be048412543cf8032091a1e5c16516f6114400581a6878f11e478b42cf88ee13a416743c59a7e32a412a8c5881cb0a441e2807d034e134c15a8fd71fa23c4c54480e50c06029605780a5087e15d42b8811b1b7e0f7420e84bd08620e62072c291078a01f40d384d308be114415a8fd7015e3f440528f13151201c4090843f023636fc12583dd07c6059420e85ef08620e741e383cb01ca036c5dd8baf04aa2f8a1e5c3cb01b232940e88d5e87972fac5e181c518110f1e4138831105220b44158365105d0f1615a8efe85a70cfc1cf82d306810f0e418882b0bea20ba1dcc17f019a08d432c8a8b0c120d9e6db84451f950c8e10a8f2285d3046c01c81211c0d05061588531015e25540a085e31879099621683b881eb180c15e406981ea01a43df40f585d20f0c07a80690022005c3e28727055e17fc575813f1d66029422187610f223b2c39687b700da2d8a07ac0f505d20f0c1e2826500d20f1c1ae83231e9a0d9a191c43f07521174285850d0a2e1f043c88323014a3a8c11283e30ca10f1e2fa87c2878b01a43dc43c380d21d140a2872686cf108c18e83c50796176435383c708650d96211831d0b76389a1a4c60310290c4e2cb8312867714342cb85d881eb03d4174c0690e12052439340f5867601a407a80bb0f6d03d613280690f820da4232846708aa118422e87ed0e4e03d43e282e90d1e1a9c78187c285d30ba41b2846508ce1154230845d0fda0fbc1a483fd07f60f3c3cf43658a16144428687910f8a0ab43b543138a1a279a180c4a90601097e1f98ec883fb336c60781b71a71041e6978d5303663672048c39304bd01a6132809106ca0dac08380bd0022007400b831300d20d9c394871b00ba07f405a8723012608a45a24367812205241b24313820e0994048836506d6166c21e80bd05820044161801707ee199c1b38067062e0c4c1ce85ad07760524230846508ce117422a87370e6a1d243974365820e166c04880bd0022))) (q (ReplayFast.packedGroup 6 0x2cac7198f550fd6301415e8039032a0a4c0b38d970aae2a6453f897515623d9c195833302321c5a0efc0b903563b9c2468d2f1e1601dc0ef8d9e9413286450b84e1141128862298e0e8b8b136c2e24a1f87fa3de250cc4e309ce2a621dbc3b709a128362dd89848a1b14345214911941a248c2738910941b138c2728912940f2f1c12b8bf6940b0a744274a018de21d5413849ff853a0a8c52b458785563a64057858693f73f645c949f983a2358a4f4c0a912bd279e6cf87358e6a30d23e2c069014e1f14328493f9c6e078a495c3af1a8d016e02d805d1181146e14b893e8933126428d47518b7e1d422a0c46d0a81048e15581228e9f17fc4954707804e1d3a0ecc3310e0d03960ec80e48d8b11cc36241e982fe07a2189c5f7062524fe2de893e8ea30a643a8498587d63a22158c2b10b850d5e16182c506ad170e2e1898493b71d2c4df495580d20e341a7483f92aa20fc46a45dd841e14f2049c51701250d6e28b835b0bb9274e1d38f971bdd273e1d98a4b02d626fa4e6c35100d126e62688500936f01a475f49b18b3a16641bf44fd94de270c0b58a4e89eb13f427a41a5834a002c0b440b5808a02d24d7c1d91ec50ec61eb83d9076126a63ff8d529333308c5a68d168127024c10443b1876217a24cbcb751c55264e1fb85b6931f05fc65f49838c3a385242ec2ad10b925ae27288d492ab20fc2728aac9257166c723490d8b36167e78285e6894b165c252451d8a3a167a452ca871b411d2621285bd05161d223a3c5f70af9024604885731f390d5e1ab806889770e3c25d4697828e2292330c90d0cc22a5c53b8a5f15262a542fa89d88c830a7c08c85bf0c811986486866112d60514549466194be0abc2ff890d0ed629dc54980a30b0a0c8c22182430e8e28fc4eb86608c830a2c3a845d183c607747cb8f6c8b9b16ec2cb810b054a190437786f10c921d542e686970ba124a607580351b451c56645871491d300d431048e7806a3eda471c0a7071a03b2470c8e111c607040e18c0291c7348c6a848e1998a32b40e38bca91bf09846a048dd977a32740e58cb691b33b8476f488b8d461dda442cb1f15ba03a2438cc0d04b22fda3ddc1b1037e34fc12c8d608d671ed43dd415b83e21acc0ad46058082125c755446f88de1812422ce7f0066066c35148279a5a07e461047c5858a1f123ffc7ff1a5e071c5f047ff836206bc602434f85860b141a780688fbb0b0c1628069071a1f723f6cf7312a6258414c8978896f149425b85768fbb0d3c789852b01020d423ecc07d01d91f5e03680e88fab28045068a0506de27fa3e2c2c30f8a01a23e9c7d31df607040e38bcc8fa7301466381c31aa51c16295806915750a6e382829b129a0a744bc41d383a6061c0c28b4083a72cdc0c88bd0837706ec3e987d50362074a3eac7d31a56071c5ee47d38392072c0d98bd68fa307c467147cf990e09e464e47c98bae293a3e2c38d06a11f0e01a80ee8e0b0a6c4b0431b9c5a0c6a0dcc70503711f060e58d148f77314c3dccc5103962eb23dbcd1f17be072c69b47b58f6a06c40df8c588f6b2ebc0d98bb28f63273c4c347a5835a070c5f047a3995e34840db8bf08ec713342b38e0883731d8c0dc81d1111506e65dd81b917a51e865e581b119311e7e57881cb15cd1e763c98be68f372f3465781b11935177e22884530bbe069a3ccc03516f51e5e124824708be00640d34795838a072c59a4793980e07145e047919de207140e18c0e8f1b17e437347859382052445f47839372271c27089c886eb1e0c4168375104d1e0e1c08377136d1dee2cd85e88eef1ddc4cb89990532267a3bbc777053a0a544d4477793420a8c4d747138bf22722150c2a10e26265a3b3c42d07ea261a3b2c11b1b991d8e3828ca91a3a06dc5f647618ec21d8c64681bf17811d8e0e881b917b11d866038cc9036e34c23aec3f70b3617f46eb4753842a01141a680e7016915062a08afa8e0f11dc01682ca816b01f405a46138e0e184a3a7c473031e36da0a6c02502991c361fa83e48c5f01a429b8ebd0a65076e24681db0c5d18b62fc870c8b8717042e1862d13051d360aa8157044114762e085c30a3a260a3a5c243052a05ac4c7470d86ea1c3474847319f3e1cc23a0c3f50e8216442db47499f2210ca3a3c295125233da32ac2430ca91d062428483130d1cee0ee8c8b049d1816021849703e2181239bc9a5048626aa39ac4431a151cc62b984911f9d1cb601c816683132de40c48d4a8e5333fc6a2817f030e061465e8d7f1fb22e22392c2111fad1c5e20082828e27267c152892a8e13079411c4547861237021b9c373047112be6d880d9011d0f6e2a384c3066213b21e8c4a10753083c57b42e5830e056a125c46d09d9085e10b8b1e82f3128410c817883bf00bc56c864e805f07b4795402383da13240ce864f1b6237ca007c00f15c2008c1d583ad005e2c3c3908adf04b2092c580402f87560e9c7dc4023801e2b841018ab915fa077c24385ad02ce2c3c6ee85731f06008c56381ab03b62c1456f80d516160cc401782e38d12188c04741df801e2b841018ab915fa2c240c88ac701aa077c0d581db161611b42ab82e3160a0bf47e183310d0e1b1c35f8f11095d0b8e0078ae108220e9c1d6840505ca378401e833f02060e3c1c88adf100603f438541df9612003c5708ab907b6) (q (ReplayFast.packedGroup 6 0x1f4c09986391b6237f461a81391e12364a09cc0dd0772023a099c0310d8a05fc6cb8d0b0902207a01dcc05005a00346a9810f1b3a072c23b83310076364c099853f05ba04e405e80e7011e30d4094861f0c4601d407d8dab0c1a3c642d084ef09da0fb419741398a7e367423b8d53039600b41cc8397186a030c6fe86230c1a0f6c6cf856d0a4614ac6cb8af702710e5e01a8e1685bb04cc29f8c051b3a0cc423b8d53039600b408781e313fa0fb416e80bd011e04a430f862301f636ac30685a109de13b4197c4c51bed0b766ce83311aa6072c06c883a826700ec6c98c051b3a0cc423b8d53039600b4006810f074202f4073808f186a04a430f861b0c4601d407d8dab0686183478c85a100f20f6c1f6842107fe34bc6cf86a909660ed4099822d1b2e155c6f483d11a1508b624d8dbc826730146a98d9d0396078c2c688d4807730146ce833108ee354c0e5802d001a03742ad8449011e367c30f8a8b1b56076417c8d97093600ec7ec8c051aa636740e58cc703c600c43ea817f0a562bdc685403b941636f40f1400d845a362c0998b931aa608b46c58de3198e062c3e982c1001a301401280d51b3a078c1e386391b6237f40428c3500e601dc697812905be055c01d80ff1d7e0682116c22d1b262e4c6a98c0505ba3674197853f0ade15ac6cb82fb1b3d0cbe6028d53172608b416e8d9d1b26009406a8397068a0cbc7738d2f0ffe01dc042861b068618940178d9f069a30d401f81eb01310cbe1638c05172600946a980d5198e1f4c0c5847f1b6e18e46d88617010a001403b80611a5e3f742698e011b2d0b766c9802501aa072c23b8331011e187c30d86231b561894306852d07b6365c6cf856d072e0d141a68c35007e01d404c81e503e23ccc685422d9c4600366a98c05172603545948b2d045a00346c983a10ade15ac29f8d971b3e064418c8d2f05f6362c6f182dd0916331c3e9842f0daa1b147c386350cae1c2419342fb8322035418c8d2f09a6009417e84711e52181435d86bf1a1618d430b86c51faa331c61a81d71e3500366a98c0501aa0bec6c58de3091638dc66386d5001a31b413088a51fbd0bee17d8a68845b30145c980251aa603540878d9d03960f8429f822d1b260cbc6c58de3198e078c0c583c70c7218d46d88657010a08e4039807703ca0684697432f821e2e4c1f081cb004a0354163833108ee21bc0478fdd0c46365c306856d07b6367a116cc051aa636740e580d5065e20e443781e305f608b2215c2f9085511260478db5089110ae19684711e31101e2368331111d10060d580b882670b740998e3687c30e846c980d7065e21fc1bd886e87730cbc1968d9d14d6362a1b0c32f0662364c1afc3091b150d462d3825a8657367c3a98c34845b378c6c5421199c204a20bcc34d1b9d04e66f48d0a821f043c40a8210821f04e41088d53057a06d41dc8d2f021e376c19185711b3e37ec116410f986a374c08781f903e2367c0bc8d0a85371af4255422d83e6342a09cc211045a2cc409c8ec3065614e46cf829b0a1e143214dcaa50a22293a09cc22d1662264408d80a71b4e3bfc328829b07160d4409c82b7080229fa1a8c7e7153a3b0416f842b1b150a6e0538e2507c20d442038b3e845b08b41ce8d9305362a64448836115450cae5518ab30a72367c28b8a4a85370e746c9835f065508b608d8e991d860a6c6c98601045a167c43e46018536364c448859f81b63012116c41f045a0de418ec31d10cd0a6e761829b056e29fc21ccab30803276448e429b9d86046c74c822d0272360c4ff829a827306d42878d9f069a30d409c810f02f2342c0f88d52845b08b46a9431d93b2216a14dca37053228a2108c31d04220a6c6a98401057a167c300843911fe29d433f89aa8873046431884390fd619fc3a889a48cff1c5c02f8d0b17263cbc33f8d97031a331a3f5c75114b518c64e18a8d124229bc38b805f0486342c5c98d6f00923f140364601897a0e5462e80ec8b3f39ac73c8e6d02321d42215caab05922a32200c96112f2254c4ec88a685370a6c1598d82863b08442cf8f85164e2cac31882bd1aa60a4c30087eb138226ac4cd89b513761cdc21585bd02320ee418e84011edd1fae6a98717110a342a38bc18702fe06146cb89fb198d18062cd8a1d0c0118c67c28f1f0e2e12f41fb8d97142618c238bcf1f00de2e4c38b814300be21ca38bc80100ba241a2cfc2111f0a25344a98d53077224c4697816b0b3d179e15682bc8b3f093468544398ea223c21dcc1e703d607b44f3432789a63dec70881a884230844193897512da10e44bb87171b3a25b44ba881706f20db46c9432784220c9c15e82ad077229fc55883b3149604642de89da87730ee421cc2bd055a10e45268d530456270221cc59b09c210e46ce8f551eca179c6a982bd1b72123415688851ade331c685817f0e6d0ee654c82bd055a0ee45204439817228246ce43b99aa608ac4da43279cd639a41dc8f71164e10ac2708e911b3a1b7c1938438877321f40a1890e86db166c7ed859e864f166c2f38f0509163f6c6c583271b250cae43e839d151e0db46c94211865602e415e8f550fd608442468f82842307946028d530356331c0ee802b0422082c61a83b91a151fae15982bc8657367419583328e2f25d4270896c86672824558896b15350cae6a98d9d164e) (ReplayFast.packedGroup 6 0x37401586cd0d89010626381e71cb60b5a01fcd9d1aa6009c6c9855b198e071423c8025000a0c9460281e3067a0374015830b011e1124216861f0c46367c19f8a8b0c1a0c8436784ed02fe131c6858e511a5d00a6263850900f1009e6ce8d53198e07140028325180a078c01580271a1600a46cb8557031a1b145b886390986131c6d88d9f1a5e02340398e50804f00ac6a981c508f20094002832502fe10d431986390c760d0c6d8860d04c6009a014cf2f0049009e6fe8545065634ba012cd53000a0c945c98027045a01040d580291b26038c60287ff09a600fc6cb819105fe009461a8f131e36367c68581f30299009601280750c263f5201fc027008206ac6ee4029835612340a98005064a0cdc6c58c050ffe00a406a84d30272367c2b58f13186a00fc03a80870c3e186c6d586250a5a365c14d849b1a1607c404c83450c5e084c29b413989a6001460283371b1607646cb856f1311010611680271726354c002832502f2364c0718c05004a023c30f86bd0082365c0c8872a80830014013822d1aa62e4c0bc8c05004a0c946c980e3011e187c304861b068608d41258d2f0272112c14d8d0b008206140f381708537159c24d84cd091a054c221863f1b8e14dc13dc2190c5d092e1168005004e354c5c98179180a00941928d9301c6023c30f86090c360d0c11a85670d2108d66028b931aa6367c1038d0b065e367c6a98b931b26038c0eb84f3186a03ac18f8347107905e60028325066e362c602802901aa023c30f861b1b6218246d583430cb614b46cb82351a1601040c282071b3e05e4697813903ce112c0b84235980a0cdc6c58325093a1cbc17b82e2845b009c5c98d53000a0c946ce8c05004a072c06a808f0c3e186c3118db10d7a0d0c306865b046a34bc1168573067908d60e584c70272365c2ab824a845b0c940e5822d1b3e05e46cb855708da0644387417981aa15b424d8179186a09ec685818503e208d213dc49b090e37446e384be845b151423b84751b16368401e82a6804f2e4c6a98005064a331c013818b180a1f4c06a808f0c3e2a2c3628f171b2e11f42d68da083b3152c17d419d88ee2232087c3071bc501862b6822c801b081c3408498800b00146c5810f00c200dc310800c810b07ac0f38734801b00146c5810f09163014663800d035606dc43d8d2e801b00146c580611dfa365c602802b001a0c246c982f71aa603740c6855f0d8a3ae431c86351b3e36c432b8085047201cc03b81e50a7634ba030c0051b16018401e8621021d01866028b93004a00146c5810f0916003417b8cc71aa61f4c06a818b00c2331c6db847d1b42372c7ef8583152204c42178592821f00146c5800d180a367408783091dfa0d842b98d971b3a364c2aa8c05198e07440f185791415043e602800d000a362c6ce8573021d06660d58b72821f2e4c01282f7198e07446a980d503160f1c030c6391b62185c39c4005801a30140028061006a354c0188d9d01de003400282f700c230146a980311b3a07641868d9708e20d6408782511a5e01dc0cc8c3501ce0b2c6cf854b092a00bc14d864c833311c403b81df0652108c0168b27165637f40f5861f0c3618246d5834305ca0b340ce802f0332342c1ff84cb1b3e128457b86a704321a7c13d8d8284a3123426981d70a0d07666a98c051b2603740ec81ab13522bb47738d970aee10ac78980751869076619680dd005a0b1c047844708e2186c6cb834304a204e4697403185ee0d8423b81d9039604cc34382c703be030c3638d9300ee30d40188d2e80c30014602802d001a0bdc663847f00c236746a987d3058e364c1868d970d8a063431c863b1b621a846fe8f29186a367c07382cb8ad63aa2163c02d01ba0cb471d808e83bf00b450882ca80c3331c01682f706c207640e886870d121b1c311808f011a01dc03a8d2f186a00c406d8d9280630c343a98d970a82367a002c00d05ee30145c98d5301aa00c40998d9d000a34944d44005980a003417b8d53172603540998d9d006200b416381df1b2e064423882ef0c3e37f40428c35000a01dc0308d2f0c32075c78986a11e52367a177c1910d7a185479480610e22367c0208c351c7a342a0efcc05001a354c17b8b9300620b1c06a81331b3a00b42b781de858f0bdc5c980d50266367401682c71b260c54196808f0c3e186c6d5834305c70b2c22381391a4a34ba09cc0770da6067468581e503d612742608c34826700b40e5833105c60762018cc051aa603540168cc70fa6062c01882ef0c72001456c403b807204a2006cc051aa6003401d8d8b1bc600dc77e8cc70fa6365c01586c50c7236c46fe8139186a0ed46c9403b801a354c602803b02660c6401a839701df06ac0774397806a0e5c6c9856b1b3e0f4430d8343077212346fc83e19a5e0f6e0eb816887a300d40168dfd077330d41dac04501ce01aa1cbc02d077204e430f861b1b560d0c1cb8d9708e20be416543978ace09446cf832f9a5e01dc0174319826614fc01d8c05005a00346a98cc70fa60b7431c86351b62195c6fe8139186a364c2b7856b1b2e367c0c680d904720c640f28ddb1a5d0b7666380310d8a05fc6cb8f2f1a1504ce01d8c05005a00346a981331dce34bc3ff82dd1b260e8405e81de85bb01dc01680dd027210ac30d8d97068608b40178d9e826730140168d53198e))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc0c38cc0831b31f40c68d048267116c24f868c801b003400185e7004a062c0b884510926124409481a90f0239da077c32301d900360068005000600940b8808f00f314d40c5400d800601e40068024810b214c42885f5109d01e60028003004a05c403c85290a760c8c009800b010e01b4074808517e5021e153875c810b149c0348153097216b410383cf1f4501e6002800302e21364012853f045a15e40a8808705ee0e241fb8dc3007a14f440a8213042a15cc03c849104be16dc1ef8317006a019c3cc80151bbe06ac123808502660f0c38580ef0e52077c4308812826707e40618bfd180611bc5e740798ae616a40b28035035601e407783c303a602640998b8e807b0fdc10c803d0439054626c82bd071a05440c540878af205c429f83991d9e370c0378079010e0f0a11ac807100a17d4400422d8006009425c818a843b0fdc1768035043103be10e8d86810f026404380ef16ce37a45c6421d985637a46804219854e12d2106cb5b1ba5082e00981a8840f149c03486670a390546109815083f3081c06181f8840f2ff40c38bce83f330bc0c38c1c83d7023c0b840e381c630840f38c1c82a3113c29e410f843a0af2071c1eb0fa102ce07180d517f5023e10982bc804f009c5c580d1168d00fe26c84a10bb900160478004805b2ac44918149112d0016001803f000a00b46a68d4f0a8602cc6a585731a8e0afc0fc810f1c56102420d85c1049204b43988d3b19c235440a8857b0356171c275410f8a86081c2fa810f153d081e0878aa083f315cc6a38a99021f0cc45f240b39a9e150c24385ad0b6a3e0c6a883bf0ae6315c2e3892b155900b601f800d0ae200fc2ba80051a9a353c26180030a86043c6a384870b5a3e0c6a88c5717ca171c0164005800a023e006803e80a302cc047805083b32ab455385f5155d058e44c88970bea2242073c41b1cbd00362b98dac800b000c01f81d9001a00d42b8800502c6062c249849102521e046ef810307663c7403680f30b6e0f7c2ca859b0622039c6e981f912ea2ac428d8a7e83f307e4491814512f507e62fa8e6083e72c5c5284163806a18ac2b980670f02377c094414d9bbe019a006c003007e00340b8818b08a203a466182bc80d7271403589be801b07642b8800302e200fc00180050ae635ac18a814d001a01541068354801b05341a2800c829b378c1b8839b1b1a36145fd8d8f02c60bf40a641ed943a38aa0efc1df075e1f320efcc6917620cc463341d9807e1cb4094418b9f0604a2016c331005a0ebc167400d9bc60e84006887f10ea22441b78bfb1b1e0cc46c2400d801a05e659e80dd02c5003606a8c0117fe00345e7417183c206ec127414d81aa04ca077c7ad1679032606a8b90813306440c28d04811f0134059408d917617d4460408b840e07cc6f54087968e06446174085982630cc12c8c2880f3037c2ed406b8bea271a030c49d0b6a0d42020c82703da07ac618403f804a000a018c20b057900be0178b5503223302017c18d03162e32014c277031605fc5b3402781c603246164025839a078c127400d89860032002c5590a9e3662001c025000600a401a848d000a008e0d58168800b354c0138d93005e365c2af80290046000c0128005064a301406e80411a5e021403b808b1b62196c11c81870062342a017c06100531f4c6638d530052365c0138d93000a0c9403c4029998e000c0118029005706ac31340299aa600140128003004600bc685817f004e364c19280291a5e301401580dd011e187c30d8a8b068636dc22386d2805f159c24d8481099a055431f8af70886371c13d40298046009c6c980251aa600141928c0500560374047861f151618241918c350052342c0bf83668053126c1d440238006009401181ab0f861f4a011c0271b26354c6cf8005064a008c6978c0501ba01dc014802e8047008c0018041004900a60a6864e8047009c6c98d53000a0c946638087198e008c6cf8d53186a07e40138d9301a215440028325180a01d40458db10cb608ea011c0271b26354c6cf8551000a0c940118d0b02fe07cc602802b01ba0dcc04740239b3e354c00283250d4a34bc602802b0045009e0128027000600d40778003004e12340128005180a0cdc6c5802d1aa60c940148d9f0ad6133401f8d9708e202646978077011a077c30f82f70c1201ac68582e5186a039c729406b806a054c02484a115ee01ac10c83870c5d0266012802700060106246803507b500a60018027091a009401a8005180a0cdc6c5802d1aa60c941f0802380ee008a013c003000a1f4c60283371b1600b40128d53064a0b742578638800700946a98005064a367404c8d970aae11b40138d93180a072c06e80031b3e00a46858187092e37a40208c35064634ba001c46d0a8211243638003029b36c404540299b3a354c22184a1186a2bdc1078d2f020e00a2013cd9d0132365c2368d530aae00940028325180a072c0138d9f0062342c0c38497008234bc3a98c35018637a2018c0491dc5009e6ce8005004a009c04c8c050062354c0e58d970aae0c942a086c70c1a36c432e814d1a16061c0f98236829b00d4002832500920ed40358c35017a01d40454031804a354c018835e827306ac5bd4099804e01867ec8024807f0c3403040279b3a354c0028325198e07140138d93007e021e6cb8079980a) (ReplayFast.packedGroup 6 0x2cc04c80b70e760c8c05cc035004a00a4294808f0a4e20a441580050ad6159c775853f035613ec79080b8816f001401280290ad6023c01a85ef0a4e14a40a9848d0a3a032c15780b68197001424680250052159c04c856b0166023c01a8529099a208407181d70349023e01280cb011e0374474800481bb00a400280250ad603c2065c029000a00942b580ec817335246168d8d1bd2340a047c3230e75022e2cd80e70bd100a6012808b0536023c065873b043200a40598e0a811f022c012829b01de1cea045c0cb006a001401284cd011602e406e833701d614dc1cf844f07ee0bb404781eb0c8a14ec38a40eb869a371c03780990182382a06ec36d000902e604580cb000a009426680b9070e0e4429b844f0316031c38a83230a7601b407440b98196001401284cd01723dac29b40b9806a166c0028025069a0e2c05c8f5501af012c074408b8196001401284cd0902126c29b834d01161cba06ac59b1325032e2f38034818703e41234079831a058a01ac0050196123401a8005004a01e406180d5046d032e0618079004a001406580d5821e1d8a061c079018601aa068c7c7137d030e00280d1091a030c04740d1818601e4065c0c700d5030e03c8005004a1334240849b0c7e14cc045cdc709fd00de04582dd006d01e600280d1004a15ac03c80cb018603c2065c005004a034403c84f90ad6159c04783c30166030e19188e70e75023e0638099006b00d42d44079800a034427c80250ad6159c03c81d70b5200d4494809901820f0a03cc00501a206ac012856b0ace14fc06381dd0352030c0658079011e08fc10a865903e22a2c63e86c51a09030e06381a90186022a068c00501a21f0c06a40cb97ca2f3c0658bfc81ab0014012856b049e322c78980ed004a00141278c8b01a2133416b40d1800a009426680d1091a141c2b5856702f202647c783c281a3001401285670132093c2b58c8b01663c4c07583c281930fd42c785b6818b0b0c16289cc8117022c5d4402583da009201bcc23018a3522012c005058e00dc0128690806f00dc063802500d5030e061807881172f940688bfa804b0b1c0028d25000a009427d80370aee0e3c1c980c7058e0f0c03782ca80f3031c6758c9f02e2352a012c0370aee0b1c0ab800501ae00944aa8395136201e47aa804b806624cc7838ddf002a012c03a840f1c0d01e600282c701d23e0415e4025800a035c27c82c7035600dc06385770a7e134c0ab83c300f23d0403789b107ee00942db84690b1e08e203cc0c701ba032403c80d501162f3a03ccb5516ce01e45c640dd818e33ac64f80791a95035e00282c709a6141c245848902521e0473b81a6804b129c18180248197056c5d44037858e001469282e5000a035c1778037066e16b43b38f5513d6397a01bc037000a0b1c06b818905de055c24082e3059d00de06b818905de01ac0bf8037061a01ba01bc06b0496032c0b180dd030a0c3c2d68033006e0b6c5d181d885df0014163818909023db2172c189000a120436482c685c711740348383097d0b7606e80c31859062616380050ade0b740c482bd01da3e846ed41898312035a16ec0050ade0b1c16e87d91ef10b7600280d7058e134c16bc645034d0b3e0768e5f008a1a4a0bfcbe5179e05fc5df40d781ae00a403542cd95d22c4c0e18ace81af00a4002856f016603c41e140b3859a035c6a480b31715035e06b80dd16f10b365f280b316790b2e26981a700fa030211dc2cb059908de04c806a831b08ec2fb818c830300d411b40998302026467542cd9a9e15246a542cb8a9e15746ca409983020262064c0c918010b1e39d829b84ee001204cc09916cd09de246818a82f305e45bc8be501ae3522131c3f71729092e125854d0ac2353a125cd490a9e364211dc89b0bf206320f9c1f3047617dc426423b949e17e452a423982520536019814c831f052444d418d912a22442f98892830b031c0148af916260612065cd49131e340a063c18d19d61f2c6a54029818e00a4675404180822662017c02f193e2de40c78d4a804f009c0658b78846f3c74308422d836a203210ec2ad0b85032e0658d48808f011c35a40e381c60f9a0c4c4bd00dd06162d385b50d0a0c1403741818312061c0c28b8c818f00a40c08c9e818303045d480c716790866322853a83d700d42cd81eb0c21081e2048e1a810f00d4043806e80d7081c0354215933626742fa899e840f35b438989c283f310c47c641eb87ee01ba0efce691006051c45441d39e8e164a0d4cba9183a30bc0b88c1880f305c424b80791679030606080d3168d05c624b8473095a3adc78a41678dfa164a0a8cfc90bd502fe43b85f510e5023604688be80f311cc0c78f370e0d01d61d3870c807b27cc21e85ed07ae1b02012c2f10731003641f8660800b003400181eb000900360018005001a00946a6803d0b3601e46a58be502e20c8c29d8c230026002c30883f71e3a03a403a407980060014012816702e100f601e8003000a01e4012403d8006001400680251a9a08b46a5803d17ca05c4191853b1846004c00580870fae01d201ec22d0af200346a58003000a00946a68be502e213640a88323184601d401e83890a7901d62b9806f1a8e2de403a80bf080d06060c08b788197032c611416789b206a4005816680db004c005806c82f302cc0bc418d831a)) (q (ReplayFast.packedGroup 6 0x27644bf406391ea240c4558927052e042c1218597047d00be01680d71eaa03dc148802f0766030403140d79eaa0a44101843d0b3617fc15e817d1fa61b6c025826301d9030616d814512c627644be40639152240416782b91d2900be148811f005e0ae403180c1028a06a452b40c18352253a031c02d1eaa0a440178fd301da0d640be80331f6e015c15c811f01ee03ec084806301820acc1098003059e258454180d7034a168c2d3825316fe18842a940c1855a08641164063884a0fbc060402f823e00b47aa82910406192c15e85ff0b4a16cc2d88063005e05147b98a57049a0a2c533823b164a05ca017c94f049a0a2c4a8842f0202261c10a8573009600ba031c0f700c60b2406bcf7712c21efc5418189131a28dc37784b3029629f408080ff1d7e085406b406381ee3ddc03180fb028a090c4ec828b03ae35a408084a9042a25a2031c1450212080c3a28967031a252c0ef807b12ba0d944af80631cfe1b0a0efc0fb0096256c074805f09520dec1f889e8823f00b41488f771eaa077c15c811f035223aa08fc02d1eaa0a447bb81df057203dc11580030dd23ddc167811e84570ab410c822b0005077e07b80fb04060af42ff85a50b66077c47b88f1114223ac2dd829f05163ecc592823b11de05ce360825b0202006c07f817283bf077c4538e9511fd077e08f8e95115a090c14582991acd047e21288a30e4e241415285bb0b2e173478084e111f201ec47d402d8522047c01682cb0766077c16682d705b725d453f864115650b5e1d982d1028a276434142d1829221a2166c2910dc1047e08f81d880cb0194536411f859a047a167c243051635ba166c29105970ae4163c003058b0a2c735422d835228da115c28b11b50866115816b043106a61458002823f0a4408f82bd0bfe0b142178277045a06a458c422d845a0b1c73582c993b23a544bc42c78292051434189d9102108b6735822d058e229a116c28b1d2a1fbc1168682858b0b140ee81a9835239b2162c2c5059239e44ec8e6a8593052438585211cd50b1620f82c5114e23fc163c64112410b16735878d0d2e1c2a0eec41f11de23c437388ea823f0a4472f811d083610642078129086209dc08f82030c960af47bb8e350b4a16cc2d88f830b123d0c0f181dd09ea0c9c162800910890b16081817307761b5a153c9d915690a6e4d582858292209213dc9351382051445f425f9d06259210ac42f1eee0b441f985d10ae60a9c12f41d983b207b410a41d9900a076448f424d8b7a093203dc431072201ea13bc0f71d26091a138c8691da2218a126c28b1309092e15c8218847f39cc137423b999a0aec394423990da052448242378cd619dc142422d9152228411982991a89088e1648b7c840308a40b5820084330864679420199da09345978b1f1a32355c1008c24843309345978b1f1a4235941008c26842f202c339814a842b3d644bb420f829201e2105c14910bd062e3fb88070fea0a8c0c5827083db051440d41eb9ea622aa0ecc1471155075e1f7842512e6052c34c84b30c1e1aa470f843300ae388a0d4c1451ec1069608582a508f626320c6c80b0546062e37b8e288313042c500898c82ff08cc0bf4185830a25fc2fb897a830b17e42fa897c83030174180417f915e0dec2548564806b0aac01a417d9fa603a20bcc59d1be905c63fd80af06ca1ff20b1c597054623ca0adcde3127d00de01b874682a30524435410f85c2151a064c599019103e615c82e881270a8c04940ef9d021e82002c5f1000901960a2895680430e54032802081d7231c0a48836811f072c04740e78f223bc44fc8bf081c71e8c3d2879a81bf12842bb40dd87d21c2a066c1c3175901961ca8064819717e42fa8a84817317e405c40c787ea16da060c1150c5210ca05cc4251f7a0da46c440a582fa029205bceeb02a102d62b58eeb037102ce2e98dc9029502661218958811f07446504087959606dc572406180c2265442c406181be033406c8b3280832a240d3834108a238ba01ecb1b0e022b4201bc61d1f5d00d6090831a80631874274402782a606e2012c05b1365000e0018005804a001410b82bc800b0094002802715b900a62278086800b03040148025000a00d40138031007a0934020822d109e05143fa403181820f0c042804109a600dc017820b15b500a60128b2f004f0094013804900c205ec25181810061009e0138f8500c200d400280c1078609dc01740278182009c030823b006a00144168891005e349440182230556051440c402780c200d40128005094200a42b58529004e0094002817b0012188401783c2805300941078005099a00d4060873b091a00a403c4061811e00940aa80050ace0d5c37680350ade3cbc01383c31e6200242408099049e05a416680608133023c0128155000a159c1ab86ed006a15bc797802707863cc4004849d06fe0eac04c8061957a018204cc6210009023e0128155000a120424e8f31002e023c4cb8f2f006a030403c408f9e62005c24e8481097e0fdc0aa84cd0e463c9c31b825a810f1164283403180621cea01ac035110a009201bc4d303ae12340d24035804a00c4163402989420554298827a804b023c01a80250052149c2948099010e1cec05a8025000a00a42b38087018e1cec2b580370171021e01a80290132023c043409980520014012856b0ace) (q (ReplayFast.packedGroup 6 0x22bc3538695169603aa0a5c8d501f21084127812f115e1a9c34a868f02b6057c4c6814a82bf03e41bd878d13b9056e127815b1c2a15f44ee415b966203e44e581b50626274477f412f81f2093c097815b0292047e08f883482b704bc07c83e90842093c3f988c506fa10cc35386951696231a0a8c60b01f104be0a8812f0c062354127815f13222cc40ad82b500e205dc0ba89cb13ba0a74666415b8c06056c15e415f820a227a0adc29311aa16ec127811b11c606d40bb8e5f13c20d6c4ef415191aa03e40a88597028a146c46341518cda03e20a5cb4b127904be097894511a60adc46a852113ed04be29780f8823f276441b4105849e093449e40f991aa03e44a18105143627d408c89e504860a5c2ff859b11a21df43bf824f049a16f414580bb050210bc33c867b0e821d54303826b0136042c63581f1043a2752085c277059d041646889e5049e041207cc8d511a203e43b280bb049e09344fa40f981f221043be877f013e27941578e30820b27644fa407b80f603a207cc9e511a227d412780f913b2286a07cc5ff13ca235446889f50efa1dfc12785210176050c4a18b85055e3a1c061865513a9035e5a586ef0c9213a446a40cb82322e9a060c4251ab502ee5078643128202ec385817713c502ee0a488ce815f0df478188d48153041c0d781c91a71028e1138ca1190e07ec63d4093837e3482048cb730f610096012883080f702a44db4065817601ea031c2c1131601a202ecaa7049a29fa025c603000500de5028894805f0fdc0bc402d806e028c148802d006e3b1408d8e670c060af414981b5009600bc3c2882e805f14fc0178a8114da2ad4449891f0fbe1f8c12189d90b2e16fc02c8229101617ec002866b0cde1d5437c86470de2064c2f0825d02be144c28a83a50d6d00be017805d10be052447a405d815e16fc2cb805d07de202c3388755000e1bc40a485e11c86142c443806510ee017c3588e1f0e1603ec763405d8b2e05ac4028ead045209ac33787550ca61bc404985e1122a142c032806f1212018c02e842f04ee2dda031c91b1226201403782df12120174111404b805a00dc14886031d8a012c04888bb1356269403189c2812306a414288b4809700dc01682910c060af40da829306923b1407f8603009606a454188ff14ae085c53e404b8352041411c85f5031a1fe40b582010452092a01bc02d006e3d54148860301220af47e9817d01da00cc1ca804b02b624cc2d187811bbd00de01b81d880cb12f473a4037805a0a4401b4063823e276201bc603058d00be0c78926805b0a4401680631cce028c0658037117e269c4d689d9005e272201bc20300ca030401b40cb8be23b0c03540c181820ecc4d289a307de0dd42708748818303040a589be818310941f78375086600bc353869516961e0c3a44037916622ec45e871b0e3222dc20f84250bf21e3414584e1005e22e44608e87006e22c2032c29b1169018e016880901ae01ac03188bf0182269a031c3cd00c601940a289a513b2270a032c92d13b224da031c8b3113a1904460402d805a028c03180cb0fca2a0448f8ab10fc229b4449805900ca2ad42cb85bf053229743388755000e1bc435885e11552143c7438a4c8197032c2f8802d0146018c14880f91d86083a07cc291005e3eaa065c02d0146018c14880cb1502247c53689d9005e2ad2065c02d0146018c7338291015e032c1058291005a399c0518063015e032c4ec802f031d032e47a8913083e3ab4211802f124e165c5a58299021502be0a8890281470a447aa8b3f1eee10bc7d48e77014600cc1068fd3013d028e7aa8b31052205f407482bd01f23a7a031c02d1cce0a4406580af025e17c400285cb00c60abc75080a30b0a1dac486832304e504be09782b7005e10e20b8c9d9156504be101812f02961e9c3d48a61049a0a2c5338e91005e3a1c36f8a6f1fc628a20a5c02f023610fc4ec852105161fa43f38a9d1556138421783f51d0e274c36084fd1a0d04be08d843f0dd204bc4878e91005e1b7c6f28920815f032c0168e67052223fc52b80af000a019403140af90ce29fc53c837909c208cc0a58a83031a09fc0da8a3714f602bc77f414b855e17fc75080a30ed624347548da8819700b408d8e67087e0a4406583b30bf20414097828b07de18b40a48856825f0ecc3fb88ed03ba08cc14584e1085e0fd44e98d4c820b21540a488ea819700b473382910196041408f812f005e2764737412f829200bc1f789d9051618b4440410581960a44082811f85160012082ce67083e032c2128291005e0414492859716960a64121810b9d621bc41e48756820b041415c81b505560862082ce6702423bfc6df8247020a042c1198291051631fa085c80702e2062a065ce670522032c1f782d10bf2052413886a90966052c38580ff885e2cfa065c11b1cce24043fc841f11f617e411984e100ca24141b288fd1d32236c28785630e8d0196148802f823617fc70e812e805b0a4401685f1005e01947aa82bd01ae0a4c0be80331f6e065406589771502247c55a811914da16fc1218597046e2972065cfab028a0612032c02f00ca3dc44bb4065805e07b40f5402f852200b4002806301ae00ba031c0630516032c53f40638be617e41458a82805f00b414882c5000900b601680d7005e018c03280c184be03040a282a68183) (ReplayFast.packedGroup 6 0xad400b8043034e114426c8ed9024601ac0ae807306661fb46644073830a05147d64043805a006c05182bb056a010c0ae877b00d5010e01682b51eea006c46e8f7500fa0ff405880ed01d201cc0f2806d017a0bdc1848042816300b400d8bc717761e4c5d28559026a2ce2051c01105760ad404b8f75002e00b400d840908363f247e8858103ca004c039807d07fa171409585c31b96120c0518ef70162057435188dd1de224cc32282f7017a010c5dd81e9176d010e0218ca9033a328a058c80901d201b416a8e7681470aec5754097856a00b45448f7500360aec05188dd1dea09642338127024a025c054841d16462b9c0e58ac481532b943808ac2812f3dd4016801b05763bc47e48fd103ca01cc03e83fd0152010c6548ca1182e171c09a897b09ca25ba021c02d0036072c06c8cc9183604d459c82310a9e335c77b8c8504d2010c04b816c81532f045e38bbb174a171c2ac813512f5028e016801b1eea01a603481c303a2358412b8d3e80d301945038257038a2f8a032cc0d038a2fba031cd1b17b5009e0778e8d1959007e54487251fa204ea00ec3fb1de6312200bc463002e115c016801d005a006c0ab8026802f005c15a8069003e00b400d815702a60564032802d003605740ac815302ae028c03187bc81471d340aa8157005a006c231815308ae028c05485010ace15ac0c1844101c502a60ab815302aa1d841348c851dd231ea051c02d0036055c0a9815911b101a600f802d0036055c0a9815502b201a4054815d0146018c3c740a980d2007c3ac8b6504861d7a034c2b5002d01963af80638486236200fc017056a007c3d387af005a006c0ab815302aa1d6c0ae80a30f161d3429487b30bea038a00fc02d0036118c22b850102ae054c3d7801f0766138c0fe401f8f4e0ecc2fc87ae803b180c2804017805a006c0ab815319150046034806500c6118422a802d0a06004400f801d002e02a2034c06500c6118422a802d0fba141c0344065805a004400f801d002e0194054cf3500d300b400d801108aa05a40dc4065805a01a421d84610586007422a80170a0e14042188e4b01520194058811b145502ee0e6801a815f06ec0f0801a815301a41c2852b069d029e64e8cad04b230ea038c0a9020e34840de8d6280cb01a432883850189006e07c801b00e20194423814911ad01c603880f9049e2e1415788d5021a091c05380af0292231446385ff0caa230c018874f01761a7446640af80e2029c5c2810d048e23541578065049e1fcc41a8837049a02ec01885ff0caa20ca053c06501f21c740a4870280e30544032c0a700e202bc032889f118e10bc46a824f018217fc46280f70216090c14b82b51aed030607c8425049e0fd446283bf0b16032a032c0a701f2051403888d5018210bc05780f9028a24f4067824f084a173c37286630e7e019449d8e5d01f617fc1fa876b0b0a0efc3d586551271033e12780f9084a173c37286630dbe19d4334828b028a0a4c15689391276090c72e867d04d609f407d811703ce31ac09640c1814e24f439f80af00ca01c421788d5049e162c2cd85ff07ea1d042db893b09ae0ad408540af8036252407c40a780e2006c3b280a7015e1e1c76b40af814e046c78682af1da63abc5b28768814f046c00d80691b4e1e22038c8d50176163407c8425049e01c446288c7019605dc44f4071817603e41278145049a04140bb89dc80cb1cf407c403182363a640348e868037006c07c80650292093c08f401b81f201940a28071003624f407c8065028a006c12780c0803700c405d801b00ca10bc2ea824f02362644598812d0f8a09d43b889d90ed901c601880bb01f201940a2842f0baa093c15d80cf087e046c3b28b3114560ad46df80a7013e030c05780710caa1da2067c0f900ca0514127893d0183276449d40a7806202ec21785d501f2093c21f811b0eca2cc477f8a2b014e027c3bc876d0eea12943b440af80c624f43b8808280e3018c49d876d0105019646a88c5118e093c320871d0e3e00c405d889f00ca3b5c3f94065918a093c38f80310176231c5a586f50d5e1bc43aa82430e3a3a1c46182a30b2e03e403288cb08460ddc21983c904dd0196462824f006202ec4638b4b0dde192407c806511920eec2c588d505161762032c8c5049e231c5a586f50d5e02bc07c4031849e0304038803101ae2772018c0cf049e235401888d50b76165c09780f907d21084127877113da03ac375835d13de01941438a0d118d03ae152876f166224f2067c12f01f20fa4210824f01d610cc3538695169627dc4f68395019d03ae1ac824f11aa033c018c0311695033e07c89f11d76280a038c0f901d6056c2cb80c101f20fa4210824f05323ac4038836b029501c6038824f029501c607c8149119a03e421083e90b2e093c14c8eb106ee052409788cb1192234c07c842107d2165c12782991d62033c0a48b4b0de6194c1c1850b0e86230c104807082b703e441a81491189030606089dd049e035e46a824d1189030607c80d711aa030441b8177140503062dd80d70b2e03e41f48421049e0e040a38433018224f4353876f02361a5474c833b13e1035e12780d6829727643f9412f80e2052c07c8421049e04bc45786ad0da21aac345837b07d212a40ad88351caa05fc0c081471396142c4f085871275056e07c8421049e)))) (q (q (ReplayFast.packedGroup 6 0x1462077c0f90036035c048802917762b0c0778127024a36e4268816b11b201fc0cf8481178a0ad431e82790f0237540bd8bb704d2061c4d040ef9776006c048810f175603bc12c815f8492236207cc01b012206dc0d680f9021e11141308bee81f32b2c06b8127024a36e426888d9033e095c5f740d781ae03e40db81ad1599043e00d80911f62067c26686ff091200a42178fcf07ea005c006860302be006c05886e30b5a0ad42d185770c7a096c08781058d4604120bec01b055605f20d7c8bb138202cc4de4113888215ac0d74095988e044c5b0403b8d462022011c03b00450206040818b1c2202520bfc4d302fd030622880c0810717cc04141818302006a0cfc19f003505fe02e801a8083069c020416f82de1ae2057c0af02fe322a06fc49d01bd07060e081c5039e2d4a0e2c1c503922d520e0cb8316ba07045c741cf839e2de20f4cbe10366303a0bcc41b081e1054205817883cf095c59d40779776321c03b8ca3194e2eec06d842a83bb17f40aa40a7814e077462a825718b5077612a88de83af07740eb40b3850e163421480b283cb10ec1a541e386720cd20f0ce971be1077e0198cf11265074e605825717e9007600e8cbb03a635f20eec1dd1996096465941dd84c209546ba41d798be310412b8c6e835f06bc6688cb504b2310a0d7c1af1af2095463941d384c231920d7c25704c231820d5c855032e21220b5c4d1091601fa0b3c8d9004e096412b8c3a82c3034c5e1415b89b201720a0c14102b635540d78d3082b707240b541419b0234a40d98d448237056403a410b97f22ed412c8c10818732445e181b1194900d600d810b115200d449287330236058415782b7170a003400f83d907c6030c218890104863a142ff88e51302056c4eb80110282105c78282d282c3059c08588a9006a24942f2816082cf006c491828d1201058620089110bfe059a085c9010766006c491828d052e042c00684011222360415c816682170ecc14b892300360a3401a8925021617c4002859b056a22f4532858502ba090c0d08cb2821710c41d98297124600d449285ff0486042c15a8f5c806b248c01a84250bea006c480828d07662d2c377864902c219dc14c87330b1a19041218919115209f4018819711c905d60d58174821b06ac0864091835637fa016c1ab0121006e016801a805306ac01440b7835602da05ac1ab016907460d58888808306ac02041cd835628820e1c1ab137106f60d585de837706ac77b41b983561e5a0dac1ab196106a60d58988815b06ac05641a783563de20d2c1ab0795068e0d58466834306ac670419f8356384a0cec1ab033d063e0d58fd0831706ac7e4418983563d5a040c1ab010106160d58264830306ac5b4417f83563dfa0bec1ab1ec505e60d58eee82ef06ac789417183563b720b2c1ab1cf904fe0d58a8881ff06ac282409b8356059204ac1ab034101fe0d5850680bb06ac0d34035876600d448e8e6900fe00b400d8ab1051e001407f805c80ff00b400d828714fe090c03f8a4b052a065c13e86790eaa273c135407f923a29fc01a8ab10fb6148455380311cd100d6558802d00361f6c48e8171050e003453f82430a4216f4553803512ea04fc08c829705b22acc14085ff0cf601fc30381f901362a8c04a8a4b055a054a0b8c02d00362ac4147891d000a29fc00185ff02e105d67ab822081473f1c37f8352811f1e7404780a282e73dcc0a3886082db06ac108416b837a346208bcee3022d05a60168a1f055626ba0b3c0051b39020e041829d1c2a0fe4365408393060ef201ac01701050046008803480430044010415f8022265a0adc01105610566008863682ab004428e41538022170a0a8c01109ad052e008884281070044041413b80221a4a09ac01104e904be0088f3c813f004404f4123802211a208fc02d042101960328ef4822f3cc42b8410d8022147405b844f08a214a47ab81a7002605ea05dc1e30175041e37f83b71f6103360668c5081f303e456241059f360a8207dcaf315aa070c59040f983622b9a075c44103fe1f2206bcac915c6070c57f40cf987206c45d540bd851239aa03fc0111112140423184cd132d003606780bd005a01fc5b98f750036035c67083c100c6003206bc02d079601fa031c0d70f6e018c1d787b881af06cc0df86d8819f01fc016819e81971f045ea40bd80fe00b40cf80bc818b1fd43fb8e8b0ff102f603f8f75005a006c0628505079602f4052887104b21eec69b40c580fe00b467040c188be074a05ecd3f17ee06c469340a58f6a314a051ccc90f3a070c6aa401f805a046c77f83fd003e049c052406580ca07446b081c300c901fe01e80a300fd02c6201840f0255028e0168796812f1dcc3cf8ac480ff3dd4021c02d0372006a01ecf75005a006c0dc80a305760ad404b802d1eea006c073803d016e00b40d1845f08a2068403f8eeb1fae2a240f9820502cd00f6016801b1eea0aec07380a3056a010c01e80b1178e0ccc05e8149122102c6016801b1eea0aec07380b101b202f63bd8078816300b400d8f750576039c6548333088232941ce885d00f205247d6403d805a006c7ba80a3151202c401e80bd03860f1458e8772817b00b400d80b1007a2a245698bf704aa1dcc5d940b1805a2a2400d81d1038a2b2c5f18acd04aa1dcc5d7404380223dd4016801b0576) (q (ReplayFast.packedGroup 6 0xe4014801510e100e6359803d037e06cc01c403d8f6e0964065403997c62fbc12c8bae806b034c06d8b58805f1e4401781cb038e06c46ce8d39033a36cc09c803903aa00d2017c1e9181e0724602819d027206840ea810a8053358462c82591a7d00560d881cb0029008601380a711b2095c12c80ce802b34dc00a81a118a5005612c80ff1a4d0046054809680130ad400480291cca006c0ce80170022006404e806d128e008401e40118012005c01980110db61c8400d819d056a168c2d78015126604d4213805d0086035c0c0802f00a100560228014805300cc00d80671ed2191400ac049043e056c11240098b5616b42d1801b033a0ad42d780290096003400d8127024a016c02f8009009e007c02c80428013002400a80570d460154029405f887a03ec55b806a80b71044051404f9cfe066c01d404b801a006c00b80f101d20e44050809d024e049409a80410086003c06b805880530ad42d185ab1cb216b400d819d009e1a8c02d802900c220242d585ad0036067415a843f0156017c37f801d009613740c7817703c615da02fc01f0085016e00d8f8f01d2027400e804302b615c202bc0170022005403d8808809f0ad42d185ab1cb216b400d819d0b5e005c02d805f0022018c00a804f00f6015a031c05500363b8c08b8e7f0aee1bfc00e83e50726035c136805680b701542d585ad0b46006c0ce85af156e016c029805f8012045c0bd845b02023ec2029c0170022014a02dc015075a03cc0cd40538206014c03a40598912070a02bc0610051014606b804304b6012e110801709121c142bf85810a4a147c12285af033e076c2b585690ace1bfc00d85290a56035c46c80e3056a18f43b983210096366c076821b0fda11040c1808d028a24bc121892c8097049415a80170096004409e803308861a8c014808d02921cda025c05104b6087a007c00f010e06b40d88ac2807f005c2c7859102360bcc0914037887a12240ee81c2804b009401b887900b2242a01bc02500b6017c00340359af6096463a403180462072016c023112900a60118830800f20043fc8007100e00a4156801b100a1bec2cd85ff0e9e3e142f481530ffa00d420480b90e820372003c01b100a0a3c402801b005a139c3fd8023000e17943f74007900a006c01687f900621bbc33b84df0b76008c003829f02320a0c0ca8141057201c2018c007006100b6003802d0dbe1a543fc803196961fda016c8050b76001c7d388008053201400d8029100e008c3fa87f9051a020c0258034805300a400d82af0bfe02dc2c280c48053006c3f787f9023220143fc828d0b7a1fd43fb874b0fe1008e0118287000e00a401681190ea205143fb402d806e1fdc407843f0052005c143800710be283438583a7085e006c01881ab1092020404183f5056e00b43018c9b02ba208a01bc029000e27643f7802904860a64143800716961bbc33b827d0036065c32489d9002e1fd4018880509d21c2a014c7f910aa008c00b8287000e0514408886b141a1c2c018884b031a2092011c801063a001e05685d500f2008c05f80290b2e12f41fb823500360f0c0ae8007010a089c405866f0eaa191c378819300ae0bac04881631c8616ec43540078baa08d42f880790786006c0ae8017050e008c05f84bd086e00a42cb8109000e00742bc857100c60e2428f803f0d46191402e8042800f119425d800709e20562003c3f7097a0e3c2db84b70296162c064870b07460fac07e82670cbe199434d800705ce2e6c08a40238046024417b85d5046a01e400d83c300de017c056807702ba007427b817101360e142eb8b5916be1104295803710cd024644385f51105008e0118091014a02b6002801b05120a3c43540a58baa08d41e1805f05ee01bc00e807909ee006c0b8815d16be026c2b58b5900520d8c14c88668123175403b403f807e010a03bc2f7046a006c1e1806f00be05740318b5d0f2a2d4a031c01b033a06640d081a50f021c2c07e80630149008e1a282f70baa08d403c801b0be2142c2eb8517010a01dc048857109720f0c037805f0136008c0e0409180f217c400d84f70122026c05e800481370bdc11a801b078601bc04d805f02ba0ad45ab4091803620541558169013618f203bc01d073215d2014c85b0bea217a00ec07709a6006c066800d01ca00a4048807f034e123424581bd00160ad415d80ad01b21714077801d03ae069c00984d302f61fb4089818881df002c00c812707a63b2408140d982ae043400d40cd8036033403b84d300fe12244708401025203bc009807d01b20ae40be87d3000a17240ec80e903be03b2077c17f00ed036600d80f508010336128807780ee006c057812900ef006c0b8801b012203bc013807701b203e413080cc81f330e412c8249191103660778077001e006c01380d7012200a4006853f024e04946dc84d102d6236403f82b504ae11ac240863d190e2ee46478c9301b203e463c8107021e07dc0fa8c9708863052087cc870a7e006c11e8de70cb2125435e8c97096215ac17c80c2820f06447968b5081f3125c0f78269030e05bc15440ef8036035c048819f021e04940834077803602440af801b004e03e407781b115ca053c06b800d048215ec0b38127024a0ad415d84d102d618f4071807f194611ac24082bf194e01dc061856b1956132424a81ff089a) (ReplayFast.packedGroup 5 0x3a40f18339070e133c0e881a907aa3e6408240118002006c15a863d0012003400581d91cd603dc3f6817311b217d404c4009856a004c00d80010242091c46c863d003a10fc09281271b7e0f742688eff009a0f8c1ec8017001a0aec78281c31f1e004400485ad0d82222a008c0010036005c006800b057616dc01385670ade3cc412b81750022030c01a802a802f0004021801d00360ad431e8017003e00cc011809f001a002c07b87ed11b201cc22083930186057412b87770012009a011c01b003e1c840008125024e035c021801d09a200cc0378067029a1a1401f83ba803f0004021801d056a10c400f800100861bfc2d785a30036035c023800d0016005c31e812b14b2047409d87ed022201cc1f283931b75007e00d8001008600840f0801c803307642c6803c801b002c15a800c8023002c0008bb917822f0c0758bc88017004400d81710015004e00080428023000415d80e30035002e00082bb005e358c0498bf08003006c00c8011135e137400e8431025600240b481a700163efc03e8013027e134c00b82bb1cfe39dc0dc83a70f020eec1fa82d9066e24cc70c815901da00047c585e3005a008c01280fb08822afa00cc011135e137400e84310256002415a81a7002e0aec0278e768023006409f801705760ad40dc801f034a01a40738065011e02a446e800d0fda096403981a30022103426d818f03163df4009807d1cee056473f811707ea3c3c2f140198576067407382b50b5a16bc2d1801f011e00343f680730ae215e40bb81bb016a056c0bc852b0a4a00240098019025602c4088840507ca00a401c803a805711040164029857602c409586dd080a04cc0f28864800300a400080d303a60582006c01b0be21dec00681a11d3500362f8877b001a006c209843d0812166c72c80810056010a006c037003600ac2f8877b0b822bac26a804900820032024c5f10ef600dc0158049017500de01585f1006e012c05d404f8ef610242cd874102a2031a024c0490035012e00d877b083610240d081308093106c20481650259010620b82071d3606142478592806f005c006877b0b82166c57580370b6e04bc2428206806f00341fa83f70ef6006c2048e9b034239dc02080428057006c2f88aeb0056137c3bd841b0b72104c204859b003a005c01b804b01aa031c2db8171076201240e88e9b1baa24cc0bd86a304f603442fc81ae809717c4045801c809313dc0aa40458576011408f80ba808b0aec00e801b0252397c2188415081e106c0da80ae807b1c2c01e8f5112e100f60a38143122d00e607482f501d900a601480db01c2079c59a402981b603845a140158d66))) (q (ReplayFast.packedGroup 3 0x10c078801b0042122400e8f8f066e030470c400b80162a440448007002e000400d804308a607347c7807e801700240008df10015001e0048001000e2964005c01d0085001e0038009001e285400d8017003220240ae8094800f00240078a15003600340058007011a08bc0ae80191959003e15a801b000204dc7358809001e0574003822f0f9e3282007c137001e1bfc00e84df0b5a168c2d7801b0012005c15d8e6b03b220242de8ab70d4602cc12d803d03a2037c19b8f46801f0ad400d800d00021d847728e6b02e61fb41218ea5006100260928013003a0ad4004801b002e0034000800f01ae18f40088f8f01e2) (q (ReplayFast.packedGroup 2 0xc003800502da000400d80450fa5001e14782891501000e02280070002006c1478002800f001c0048902800f0514000801b02da001c000801d001217944b240098002006c14480450005001e05d8001800e00040b8801a8003006c00081a1000d0006003819d000203fc00a4007800e002400b80010016) (ReplayFast.packedGroup 0 0x10036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21143 : (runProg 6 (evenMask 217) (s21143,get4 s21143 0) p21143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h88 h90 h92 h93 h96 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1457 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4746 u76 76) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1164,(R Z5476 u112 112),Z1164,Z1164⟩,⟨(R u45 Z2312 45),(R Z7006 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u65 Z239 65),Z4882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1489,(R (R (R Z5745 u93 93) u112 112) u126 126),Z1489,Z1489⟩,⟨(R u113 Z2549 113),Z7405,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨(R u78 Z503 78),(R (R Z5008 u76 76) u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1862,Z6406,Z1862,Z1862⟩,⟨(R Z2782 u126 126),Z7532,(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z3988 u84 84)⟩,⟨⟨Z992,(R Z5313 u84 84),Z992,Z992⟩,⟨Z2069,(R Z6824 u88 88),Z2069,Z2069⟩,⟨(R u113 Z2924 113),Z7772,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4785 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),(R (R Z5521 u91 91) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2330 45),Z7098,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3378⟩,⟨⟨Z332,(R (R Z4925 u76 76) u91 91),Z332,Z332⟩,⟨Z1589,Z5834,Z1589,Z1589⟩,⟨(R u113 Z2614 113),(R Z7426 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩,⟨⟨(R u109 Z657 109),(R (R Z5050 u76 76) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1925 109),(R Z6492 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2818,(R Z7577 u88 88),Z2818,Z2818⟩,(R Z4066 u76 76)⟩,⟨⟨(R Z1089 u93 93),(R (R (R Z5352 u84 84) u91 91) u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R Z2101 u112 112),Z6872,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u107 Z3042 107),Z7796,(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4480 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4808 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z5561 u112 112),Z1254,Z1254⟩,⟨(R u16 Z2455 16),Z7194,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3501⟩,⟨⟨(R u16 Z355 16),(R (R Z4951 u76 76) u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6012,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2681,Z7456,Z2681,Z2681⟩,Z3800⟩,⟨⟨Z776,Z5216,Z776,Z776⟩,⟨(R Z1994 u70 70),(R Z6726 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2841,(R Z7641 u88 88),Z2841,Z2841⟩,(R Z4206 u91 91)⟩,⟨⟨Z1106,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1106,Z1106⟩,⟨Z2206,(R Z6938 u70 70),Z2206,Z2206⟩,(R u109 Z3143 109),(R Z4540 u93 93)⟩⟩,⟨⟨⟨Z164,(R Z4848 u91 91),Z164,Z164⟩,⟨(R u26 Z1327 26),(R (R Z5682 u91 91) u112 112),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u113 Z2516 113),Z7242,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3564⟩,⟨⟨(R u16 Z371 16),(R Z4973 u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1780,Z6298,Z1780,Z1780⟩,⟨Z2748,Z7490,Z2748,Z2748⟩,Z3874⟩,⟨⟨Z906,(R (R Z5263 u93 93) u112 112),Z906,Z906⟩,⟨Z2053,Z6791,Z2053,Z2053⟩,⟨Z2860,(R Z7683 u88 88),Z2860,Z2860⟩,(R (R Z4272 u84 84) u93 93)⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z5447 u91 91),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u107 Z2239 107),(R Z6970 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3237,(R (R Z4702 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4768 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1173,(R Z5483 u112 112),Z1173,Z1173⟩,⟨(R u109 Z2316 109),(R Z7023 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3322⟩,⟨⟨Z270,(R Z4889 u112 112),Z270,Z270⟩,⟨(R u26 Z1524 26),Z5792,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2553 113),Z7412,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨(R u43 Z522 43),(R (R Z5027 u76 76) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1876,Z6430,Z1876,Z1876⟩,⟨(R Z2786 u126 126),Z7537,(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R Z4008 u93 93)⟩,⟨⟨Z999,(R Z5319 u84 84),Z999,Z999⟩,⟨Z2081,Z6848,Z2081,Z2081⟩,⟨Z2942,Z7780,Z2942,Z2942⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4792 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1207,(R (R Z5527 u91 91) u112 112),Z1207,Z1207⟩,⟨(R u45 Z2335 45),Z7119,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3434⟩,⟨⟨Z336,(R Z4933 u76 76),Z336,Z336⟩,⟨(R Z1596 u32 32),(R (R Z5855 u112 112) u126 126),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨Z2647,(R Z7430 u88 88),Z2647,Z2647⟩,Z3759⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z5193 u84 84),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1950,Z6598,Z1950,Z1950⟩,⟨Z2822,Z7597,Z2822,Z2822⟩,(R Z4088 u76 76)⟩,⟨⟨(R Z1094 u93 93),(R (R Z5362 u84 84) u91 91),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6892 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3089 124),Z7839,(R u124 Z3089 124),(R u124 Z3089 124)⟩,(R (R Z4496 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4814 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),Z5576,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R u49 Z2493 49),Z7201,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3517⟩,⟨⟨Z359,(R Z4957 u76 76),Z359,Z359⟩,⟨Z1742,(R Z6052 u70 70),Z1742,Z1742⟩,⟨(R u49 Z2694 49),Z7464,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3817⟩,⟨⟨(R u16 Z795 16),Z5221,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z2017,Z6740,Z2017,Z2017⟩,⟨Z2845,(R Z7654 u88 88),Z2845,Z2845⟩,Z4228⟩,⟨⟨Z1110,(R (R Z5417 u84 84) u126 126),Z1110,Z1110⟩,⟨(R u43 Z2214 43),(R Z6943 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3171,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4855 u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1371,(R Z5694 u91 91),Z1371,Z1371⟩,⟨(R u113 Z2521 113),Z7261,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4978 u76 76),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u43 Z1789 43),Z6314,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2755,(R Z7501 u88 88),Z2755,Z2755⟩,Z3879⟩,⟨⟨(R Z934 u90 90),Z5284,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2057,Z6798,Z2057,Z2057⟩,⟨Z2868,Z7700,Z2868,Z2868⟩,Z4314⟩,⟨⟨Z1150,(R (R Z5452 u91 91) u126 126),Z1150,Z1150⟩,⟨(R u43 Z2243 43),(R (R Z6975 u70 70) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3260,(R Z4708 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4773 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1188,Z5495,Z1188,Z1188⟩,⟨(R u109 Z2322 109),(R Z7036 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩,⟨⟨Z300,(R Z4894 u112 112),Z300,Z300⟩,⟨(R u96 (R u78 Z1559 78) 96),Z5819,(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u113 Z2557 113),Z7417,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5032 u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1884,Z6446,Z1884,Z1884⟩,⟨Z2797,Z7545,Z2797,Z2797⟩,Z4036⟩,⟨⟨Z1008,(R Z5323 u84 84),Z1008,Z1008⟩,⟨Z2088,Z6853,Z2088,Z2088⟩,⟨(R u124 Z2986 124),Z7784,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4798 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1214,(R Z5534 u93 93),Z1214,Z1214⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7142,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3465⟩,⟨⟨Z347,(R (R Z4938 u76 76) u84 84),Z347,Z347⟩,⟨Z1618,(R (R Z5864 u112 112) u126 126),Z1618,Z1618⟩,⟨(R Z2653 u60 60),Z7435,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3763⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5203 u84 84) u112 112),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1962,Z6696,Z1962,Z1962⟩,⟨Z2833,Z7608,Z2833,Z2833⟩,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z1098,(R Z5384 u84 84),Z1098,Z1098⟩,⟨Z2176,(R Z6908 u70 70),Z2176,Z2176⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7849,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩,(R (R Z4508 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4824 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1313 26),(R Z5582 u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u113 Z2507 113),(R Z7215 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3525⟩,⟨⟨Z363,(R (R Z4961 u76 76) u112 112),Z363,Z363⟩,⟨Z1768,(R Z6086 u70 70),Z1768,Z1768⟩,⟨(R u113 Z2713 113),Z7477,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5252 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2044,Z6780,Z2044,Z2044⟩,⟨Z2850,(R Z7658 u88 88),Z2850,Z2850⟩,(R Z4248 u126 126)⟩,⟨⟨Z1114,Z5424,Z1114,Z1114⟩,⟨(R u107 Z2226 107),(R Z6954 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3182,Z4652⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4869,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1385 u28 28),(R (R Z5703 u91 91) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2525 49),Z7279,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3578⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z4997 u76 76) u91 91) u112 112),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u107 Z1827 107),Z6336,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2763,(R Z7507 u88 88),Z2763,Z2763⟩,Z3883⟩,⟨⟨Z959,(R Z5298 u112 112),Z959,Z959⟩,⟨Z2061,(R Z6806 u88 88),Z2061,Z2061⟩,⟨(R Z2888 u88 88),Z7707,(R Z2888 u88 88),(R Z2888 u88 88)⟩,(R Z4326 u93 93)⟩,⟨⟨Z1154,(R Z5457 u93 93),Z1154,Z1154⟩,⟨(R u43 Z2251 43),(R (R Z6981 u70 70) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3264,(R (R Z4735 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1192,(R (R Z5501 u112 112) u126 126),Z1192,Z1192⟩,⟨(R u109 Z2326 109),Z7073,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨Z323,Z4900,Z323,Z323⟩,⟨Z1585,(R Z5828 u112 112),Z1585,Z1585⟩,⟨(R u49 Z2588 49),Z7421,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩,⟨⟨(R u45 Z634 45),(R Z5043 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1888,(R Z6476 u88 88),Z1888,Z1888⟩,⟨Z2809,(R Z7570 u88 88),Z2809,Z2809⟩,(R (R Z4058 u76 76) u84 84)⟩,⟨⟨Z1063,(R (R Z5329 u84 84) u93 93),Z1063,Z1063⟩,⟨(R Z2097 u112 112),Z6863,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7791,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩,(R Z4416 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4804,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1224,(R Z5538 u93 93),Z1224,Z1224⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7189,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3495⟩,⟨⟨Z351,(R (R Z4946 u76 76) u84 84),Z351,Z351⟩,⟨(R u96 (R u92 Z1658 92) 96),Z5978,(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨(R u124 Z2665 124),Z7442,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3793⟩,⟨⟨(R Z772 u80 80),Z5208,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1983,(R (R Z6719 u70 70) u88 88),Z1983,Z1983⟩,⟨Z2837,Z7629,Z2837,Z2837⟩,(R Z4120 u76 76)⟩,⟨⟨Z1102,(R Z5396 u84 84),Z1102,Z1102⟩,⟨Z2201,(R Z6933 u70 70),Z2201,Z2201⟩,Z3105,(R Z4524 u93 93)⟩⟩,⟨⟨⟨Z158,(R Z4843 u91 91),Z158,Z158⟩,⟨(R u26 Z1317 26),(R (R Z5659 u91 91) u93 93),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u113 Z2511 113),(R Z7234 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩,⟨⟨(R u16 Z367 16),(R (R Z4967 u76 76) u91 91),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1774,(R Z6124 u88 88),Z1774,Z1774⟩,⟨(R u113 Z2720 113),Z7484,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5257 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2049,Z6787,Z2049,Z2049⟩,⟨Z2855,(R Z7666 u88 88),Z2855,Z2855⟩,(R Z4258 u84 84)⟩,⟨⟨Z1130,(R Z5429 u126 126),Z1130,Z1130⟩,⟨(R u107 Z2230 107),(R Z6963 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3232,Z4680⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4875,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1477,(R (R Z5727 u93 93) u112 112),Z1477,Z1477⟩,⟨(R u49 Z2529 49),Z7398,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3593⟩,⟨⟨(R u65 Z446 65),(R (R Z5003 u76 76) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1849,Z6368,Z1849,Z1849⟩,⟨Z2773,Z7519,Z2773,Z2773⟩,Z3889⟩,⟨⟨(R Z985 u84 84),(R Z5306 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2065,(R Z6820 u88 88),Z2065,Z2065⟩,⟨(R Z2892 u88 88),Z7721,(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z4342⟩,⟨⟨Z1158,(R (R Z5462 u93 93) u126 126),Z1158,Z1158⟩,⟨(R u45 Z2301 45),(R Z6991 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3278,(R (R Z4740 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4747 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1165,(R Z5479 u126 126),Z1165,Z1165⟩,⟨(R u109 Z2313 109),(R Z7007 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨(R Z244 u70 70),(R Z4884 u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1490,(R (R Z5746 u93 93) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2550 113),Z7406,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5010 u76 76) u93 93) u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1870,Z6418,Z1870,Z1870⟩,⟨Z2783,Z7533,Z2783,Z2783⟩,Z3990⟩,⟨⟨Z993,(R (R Z5315 u84 84) u91 91),Z993,Z993⟩,⟨Z2076,(R Z6825 u88 88),Z2076,Z2076⟩,⟨(R u113 Z2928 113),Z7775,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4362 u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z4787 u84 84) u91 91),Z35,Z35⟩,⟨(R Z1198 u88 88),(R Z5524 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2331 45),(R Z7109 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3380⟩,⟨⟨Z333,(R (R Z4926 u76 76) u93 93),Z333,Z333⟩,⟨Z1590,(R Z5843 u112 112),Z1590,Z1590⟩,⟨(R u113 Z2616 113),(R Z7427 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3739⟩,⟨⟨(R u109 Z659 109),(R (R Z5052 u76 76) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 Z1931 109),Z6520,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2819,Z7579,Z2819,Z2819⟩,(R Z4068 u76 76)⟩,⟨⟨(R Z1090 u93 93),(R (R Z5355 u84 84) u91 91),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6873,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7811,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩,(R Z4484 u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4809,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1255 26),(R Z5567 u112 112),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2456,Z7196,Z2456,Z2456⟩,Z3505⟩,⟨⟨Z356,(R Z4952 u76 76),Z356,Z356⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6042 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2682 49),Z7457,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3810⟩,⟨⟨(R u16 Z782 16),(R Z5217 u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1995 u70 70),(R Z6729 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2842,(R Z7642 u88 88),Z2842,Z2842⟩,(R Z4208 u91 91)⟩,⟨⟨Z1107,(R (R Z5411 u84 84) u112 112),Z1107,Z1107⟩,⟨(R u43 Z2210 43),(R Z6940 u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3145 109),(R (R Z4548 u93 93) u126 126)⟩⟩,⟨⟨⟨Z174,(R Z4851 u93 93),Z174,Z174⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5683 u91 91),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u113 Z2517 113),Z7246,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3566⟩,⟨⟨Z372,(R (R Z4974 u76 76) u112 112),Z372,Z372⟩,⟨Z1781,Z6300,Z1781,Z1781⟩,⟨Z2749,Z7492,Z2749,Z2749⟩,Z3875⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z5264 u93 93),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z2054,Z6793,Z2054,Z2054⟩,⟨Z2864,(R Z7684 u88 88),Z2864,Z2864⟩,(R Z4288 u84 84)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z5448 u91 91),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u107 Z2240 107),(R (R Z6971 u70 70) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3238,(R (R Z4703 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1185,Z5484,Z1185,Z1185⟩,⟨(R u109 Z2317 109),(R Z7025 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3326⟩,⟨⟨(R Z271 u14 14),Z4890,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1526 26),Z5798,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u113 Z2554 113),Z7414,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3654⟩,⟨⟨(R u43 Z531 43),(R Z5028 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1879,Z6434,Z1879,Z1879⟩,⟨Z2787,Z7538,Z2787,Z2787⟩,Z4026⟩,⟨⟨Z1001,(R Z5320 u84 84),Z1001,Z1001⟩,⟨Z2082,Z6850,Z2082,Z2082⟩,⟨Z2946,Z7781,Z2946,Z2946⟩,(R Z4374 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4794 u84 84) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1208,(R Z5528 u91 91),Z1208,Z1208⟩,⟨(R u45 Z2337 45),Z7138,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3436⟩,⟨⟨Z340,(R (R Z4935 u76 76) u126 126),Z340,Z340⟩,⟨(R u96 Z1606 96),(R Z5856 u112 112),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2649 u60 60),(R Z7431 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3760⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z5194 u84 84),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1953,Z6599,Z1953,Z1953⟩,⟨Z2823,Z7601,Z2823,Z2823⟩,(R Z4092 u76 76)⟩,⟨⟨Z1095,(R (R (R Z5368 u84 84) u93 93) u112 112),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6902 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7844,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,(R Z4498 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4815 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5577 u112 112),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u49 Z2495 49),Z7204,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3519⟩,⟨⟨Z360,(R Z4958 u76 76),Z360,Z360⟩,⟨Z1754,(R (R Z6054 u70 70) u88 88),Z1754,Z1754⟩,⟨(R u49 Z2699 49),Z7466,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3820⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5224 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2028,Z6742,Z2028,Z2028⟩,⟨Z2847,(R Z7655 u88 88),Z2847,Z2847⟩,(R Z4236 u112 112)⟩,⟨⟨Z1111,(R Z5419 u91 91),Z1111,Z1111⟩,⟨(R u43 Z2222 43),(R Z6944 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3173,Z4608⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4857 u93 93) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1381 u28 28),(R (R Z5698 u91 91) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2522,Z7263,Z2522,Z2522⟩,Z3574⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (R Z4991 u76 76) u91 91) u93 93),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u107 Z1815 107),Z6316,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2756,(R Z7503 u88 88),Z2756,Z2756⟩,Z3880⟩,⟨⟨Z941,Z5286,Z941,Z941⟩,⟨Z2058,Z6800,Z2058,Z2058⟩,⟨Z2869,Z7701,Z2869,Z2869⟩,Z4316⟩,⟨⟨Z1151,(R Z5453 u91 91),Z1151,Z1151⟩,⟨(R u43 Z2246 43),(R (R Z6976 u70 70) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3261,(R Z4716 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1189,(R Z5497 u126 126),Z1189,Z1189⟩,⟨(R u109 Z2323 109),Z7044,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨Z310,(R (R Z4896 u112 112) u126 126),Z310,Z310⟩,⟨Z1572,(R Z5823 u112 112),Z1572,Z1572⟩,⟨(R u113 Z2558 113),Z7418,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3708⟩,⟨⟨(R u16 Z576 16),(R (R Z5034 u76 76) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1885,(R Z6458 u88 88),Z1885,Z1885⟩,⟨Z2802,Z7552,Z2802,Z2802⟩,(R Z4044 u126 126)⟩,⟨⟨(R Z1010 u28 28),(R (R Z5325 u84 84) u126 126),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z2091,Z6855,Z2091,Z2091⟩,⟨(R (R Z2997 u90 90) u126 126),Z7786,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1220,(R Z5535 u93 93),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7143,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3488⟩,⟨⟨Z348,(R (R (R Z4940 u76 76) u84 84) u91 91),Z348,Z348⟩,⟨(R (R Z1624 u91 91) u93 93),(R Z5865 u112 112),(R (R Z1624 u91 91) u93 93),(R (R Z1624 u91 91) u93 93)⟩,⟨(R Z2654 u60 60),Z7436,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3765⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z5204 u84 84),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1963,(R Z6713 u70 70),Z1963,Z1963⟩,⟨Z2834,Z7609,Z2834,Z2834⟩,(R Z4106 u76 76)⟩,⟨⟨Z1099,(R Z5389 u84 84),Z1099,Z1099⟩,⟨Z2177,(R Z6913 u70 70),Z2177,Z2177⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7851,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩,(R Z4510 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1314 26),Z5583,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u113 Z2508 113),Z7223,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3540⟩,⟨⟨(R u16 Z364 16),(R Z4962 u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1770,(R Z6088 u70 70),Z1770,Z1770⟩,⟨(R u113 Z2714 113),Z7479,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5253 u91 91) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2046,(R Z6781 u88 88),Z2046,Z2046⟩,⟨Z2851,(R Z7659 u88 88),Z2851,Z2851⟩,Z4252⟩,⟨⟨Z1115,Z5425,Z1115,Z1115⟩,⟨(R u107 Z2227 107),(R (R Z6959 u70 70) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3183,(R Z4656 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4871 u112 112),Z194,Z194⟩,⟨Z1467,(R Z5704 u91 91),Z1467,Z1467⟩,⟨(R u49 Z2526 49),Z7281,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3579⟩,⟨⟨(R u65 Z434 65),(R (R Z4998 u76 76) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u107 Z1830 107),Z6348,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2764,(R Z7511 u88 88),Z2764,Z2764⟩,Z3884⟩,⟨⟨Z981,Z5302,Z981,Z981⟩,⟨Z2062,Z6810,Z2062,Z2062⟩,⟨(R Z2889 u88 88),Z7708,(R Z2889 u88 88),(R Z2889 u88 88)⟩,(R Z4328 u93 93)⟩,⟨⟨Z1155,(R Z5458 u93 93),Z1155,Z1155⟩,⟨(R u107 Z2270 107),(R Z6983 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3266,(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4782 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,(R Z5502 u112 112),Z1193,Z1193⟩,⟨(R u109 Z2327 109),Z7078,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩,⟨⟨Z328,(R Z4903 u126 126),Z328,Z328⟩,⟨Z1586,(R (R Z5830 u112 112) u126 126),Z1586,Z1586⟩,⟨(R u113 Z2602 113),Z7422,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5045 u76 76) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1889,(R Z6478 u88 88),Z1889,Z1889⟩,⟨Z2810,(R Z7571 u88 88),Z2810,Z2810⟩,(R (R Z4060 u76 76) u84 84)⟩,⟨⟨Z1064,(R (R Z5335 u84 84) u112 112),Z1064,Z1064⟩,⟨Z2098,Z6869,Z2098,Z2098⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7792,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1225 u32 32),(R (R Z5540 u93 93) u126 126),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7190 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3496⟩,⟨⟨Z352,(R (R (R Z4947 u76 76) u84 84) u112 112),Z352,Z352⟩,⟨(R u96 (R u92 Z1664 92) 96),(R Z5984 u88 88),(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨Z2666,Z7443,Z2666,Z2666⟩,Z3794⟩,⟨⟨(R Z773 u80 80),(R Z5210 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1991 u70 70),(R Z6720 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2838,(R Z7634 u88 88),Z2838,Z2838⟩,(R Z4192 u84 84)⟩,⟨⟨Z1103,(R (R Z5398 u84 84) u112 112),Z1103,Z1103⟩,⟨Z2202,(R (R Z6934 u70 70) u88 88),Z2202,Z2202⟩,(R u45 Z3108 45),(R Z4528 u93 93)⟩⟩,⟨⟨⟨Z159,(R (R Z4844 u91 91) u112 112),Z159,Z159⟩,⟨(R u26 Z1324 26),(R (R Z5675 u91 91) u112 112),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u113 Z2512 113),(R Z7236 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3550⟩,⟨⟨(R u16 Z368 16),(R (R Z4968 u76 76) u93 93),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1775,Z6140,Z1775,Z1775⟩,⟨(R u113 Z2725 113),Z7485,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3866⟩,⟨⟨Z883,(R Z5259 u93 93),Z883,Z883⟩,⟨Z2050,Z6788,Z2050,Z2050⟩,⟨Z2856,(R Z7669 u88 88),Z2856,Z2856⟩,(R (R Z4266 u84 84) u91 91)⟩,⟨⟨Z1139,Z5430,Z1139,Z1139⟩,⟨(R u107 Z2232 107),(R Z6964 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3234,(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4876,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1480,(R (R Z5733 u93 93) u112 112),Z1480,Z1480⟩,⟨(R u49 Z2530 49),(R Z7399 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3595⟩,⟨⟨Z459,(R (R Z5004 u76 76) u93 93),Z459,Z459⟩,⟨Z1850,Z6372,Z1850,Z1850⟩,⟨Z2776,Z7520,Z2776,Z2776⟩,(R Z3974 u76 76)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5308 u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2066,(R Z6821 u88 88),Z2066,Z2066⟩,⟨(R u49 Z2902 49),Z7729,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4344⟩,⟨⟨Z1159,(R Z5463 u93 93),Z1159,Z1159⟩,⟨(R u45 Z2306 45),(R Z7003 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3290 u32 32) u60 60),(R Z4743 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4749 u76 76) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1166,Z5481,Z1166,Z1166⟩,⟨(R u109 Z2314 109),(R Z7008 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3318⟩,⟨⟨(R Z268 u14 14),Z4885,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1492,(R Z5749 u93 93),Z1492,Z1492⟩,⟨(R u113 Z2551 113),Z7407,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩,⟨⟨Z512,(R (R Z5011 u76 76) u93 93),Z512,Z512⟩,⟨Z1873,Z6422,Z1873,Z1873⟩,⟨(R Z2784 u126 126),Z7534,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3992⟩,⟨⟨Z995,(R (R Z5316 u84 84) u93 93),Z995,Z995⟩,⟨Z2078,Z6833,Z2078,Z2078⟩,⟨(R u113 Z2934 113),Z7776,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4788 u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u88 88),(R Z5525 u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2332 45),(R Z7110 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3382⟩,⟨⟨Z334,(R Z4931 u76 76),Z334,Z334⟩,⟨Z1591,(R Z5846 u112 112),Z1591,Z1591⟩,⟨(R u113 Z2617 113),(R Z7428 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩,⟨⟨(R u78 Z703 78),(R Z5053 u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1943,Z6572,Z1943,Z1943⟩,⟨Z2820,Z7580,Z2820,Z2820⟩,(R (R Z4076 u76 76) u91 91)⟩,⟨⟨Z1091,(R (R (R Z5358 u84 84) u91 91) u112 112),Z1091,Z1091⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6886 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7819,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩,(R Z4488 u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4811 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1260 26),(R Z5572 u112 112),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R u49 Z2490 49),Z7198,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩,⟨⟨Z357,(R (R Z4954 u76 76) u91 91),Z357,Z357⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6044 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2686 49),Z7459,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3813⟩,⟨⟨(R u16 Z784 16),Z5218,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1996,(R Z6736 u88 88),Z1996,Z1996⟩,⟨Z2843,(R Z7652 u88 88),Z2843,Z2843⟩,(R Z4212 u93 93)⟩,⟨⟨Z1108,(R (R Z5413 u84 84) u126 126),Z1108,Z1108⟩,⟨(R u43 Z2212 43),(R Z6941 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3153 u93 93) u126 126),(R Z4552 u93 93)⟩⟩,⟨⟨⟨Z180,(R Z4853 u93 93),Z180,Z180⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5689 u91 91),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u113 Z2518 113),Z7247,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3569⟩,⟨⟨(R u16 Z373 16),(R Z4975 u76 76),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1782,(R Z6302 u88 88),Z1782,Z1782⟩,⟨Z2750,Z7493,Z2750,Z2750⟩,Z3876⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5266 u93 93) u126 126),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z2055,(R Z6794 u88 88),Z2055,Z2055⟩,⟨Z2865,(R Z7686 u88 88),Z2865,Z2865⟩,(R Z4292 u84 84)⟩,⟨⟨Z1148,(R (R Z5449 u91 91) u112 112),Z1148,Z1148⟩,⟨(R u107 Z2241 107),(R (R Z6973 u70 70) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3252,(R (R Z4704 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4770,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,(R Z5489 u112 112),Z1186,Z1186⟩,⟨(R u109 Z2320 109),(R Z7032 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3328⟩,⟨⟨(R Z272 u14 14),(R Z4892 u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1528,(R Z5810 u112 112),Z1528,Z1528⟩,⟨(R u113 Z2555 113),Z7415,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩,⟨⟨(R u107 Z551 107),(R Z5030 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1882,Z6438,Z1882,Z1882⟩,⟨Z2795,Z7543,Z2795,Z2795⟩,Z4028⟩,⟨⟨Z1002,(R Z5321 u84 84),Z1002,Z1002⟩,⟨Z2085,Z6851,Z2085,Z2085⟩,⟨(R u26 Z2965 26),Z7782,(R u26 Z2965 26),(R u26 Z2965 26)⟩,(R Z4376 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4795 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1211,(R (R Z5530 u91 91) u126 126),Z1211,Z1211⟩,⟨(R u109 Z2360 109),Z7139,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3437⟩,⟨⟨Z343,(R Z4936 u76 76),Z343,Z343⟩,⟨(R u96 Z1607 96),(R Z5858 u126 126),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2650 u60 60),(R Z7432 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3761⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z5196 u84 84) u91 91),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1956,Z6600,Z1956,Z1956⟩,⟨Z2828,Z7602,Z2828,Z2828⟩,(R Z4096 u76 76)⟩,⟨⟨Z1096,(R (R (R Z5371 u84 84) u93 93) u126 126),Z1096,Z1096⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6904 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7846,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩,(R Z4500 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5579 u112 112) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u49 Z2505 49),Z7206,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3521⟩,⟨⟨(R u16 Z361 16),(R Z4959 u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1755,(R (R Z6056 u70 70) u88 88),Z1755,Z1755⟩,⟨(R u113 Z2708 113),Z7467,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3825⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5230 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2032,Z6758,Z2032,Z2032⟩,⟨Z2848,(R Z7656 u88 88),Z2848,Z2848⟩,Z4240⟩,⟨⟨Z1112,(R Z5420 u93 93),Z1112,Z1112⟩,⟨(R u43 Z2224 43),(R Z6945 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3179,Z4636⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4858 u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1382 u28 28),(R (R (R Z5700 u91 91) u112 112) u126 126),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2523 49),Z7264,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z4994 u76 76) u91 91),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u107 Z1818 107),Z6332,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2757,(R Z7504 u88 88),Z2757,Z2757⟩,Z3881⟩,⟨⟨Z957,(R Z5287 u112 112),Z957,Z957⟩,⟨Z2059,Z6801,Z2059,Z2059⟩,⟨Z2872,Z7703,Z2872,Z2872⟩,(R Z4322 u91 91)⟩,⟨⟨Z1152,(R Z5455 u93 93),Z1152,Z1152⟩,⟨(R u43 Z2247 43),(R (R Z6978 u70 70) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3262,(R Z4732 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1190,Z5498,Z1190,Z1190⟩,⟨(R u109 Z2324 109),Z7069,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩,⟨⟨Z320,(R Z4897 u112 112),Z320,Z320⟩,⟨Z1583,(R Z5826 u126 126),Z1583,Z1583⟩,⟨(R u49 Z2576 49),Z7419,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩,⟨⟨(R Z589 u28 28),(R (R Z5040 u76 76) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1886,(R Z6460 u88 88),Z1886,Z1886⟩,⟨Z2805,(R Z7567 u88 88),Z2805,Z2805⟩,Z4048⟩,⟨⟨Z1042,(R Z5326 u84 84),Z1042,Z1042⟩,⟨Z2094,Z6857,Z2094,Z2094⟩,⟨Z2999,Z7788,Z2999,Z2999⟩,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4801 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1222 u32 32),(R Z5536 u93 93),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7144,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3489⟩,⟨⟨Z349,(R (R (R Z4941 u76 76) u84 84) u93 93),Z349,Z349⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (R Z5868 u112 112) u126 126),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u124 Z2659 124),Z7438,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3767⟩,⟨⟨(R u16 Z732 16),(R (R Z5206 u84 84) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1972,(R Z6716 u70 70),Z1972,Z1972⟩,⟨Z2835,Z7614,Z2835,Z2835⟩,(R Z4108 u76 76)⟩,⟨⟨Z1100,(R (R Z5392 u84 84) u112 112),Z1100,Z1100⟩,⟨Z2178,(R Z6916 u70 70),Z2178,Z2178⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7852,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩,(R Z4512 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4838 u91 91) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1315 26),(R Z5586 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u113 Z2509 113),(R Z7227 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3545⟩,⟨⟨Z365,(R (R Z4964 u76 76) u126 126),Z365,Z365⟩,⟨Z1771,(R Z6100 u70 70),Z1771,Z1771⟩,⟨(R u113 Z2718 113),Z7482,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3835⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5254 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2047,Z6784,Z2047,Z2047⟩,⟨Z2852,(R Z7663 u88 88),Z2852,Z2852⟩,(R Z4254 u84 84)⟩,⟨⟨Z1126,(R Z5426 u112 112),Z1126,Z1126⟩,⟨(R u107 Z2228 107),(R Z6960 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3211,(R Z4668 u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4872,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1468,(R (R Z5720 u93 93) u112 112),Z1468,Z1468⟩,⟨(R u49 Z2527 49),Z7289,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3589⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5000 u76 76) u91 91) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1833,Z6350,Z1833,Z1833⟩,⟨Z2770,Z7513,Z2770,Z2770⟩,Z3885⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z5303 u112 112),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z2063,Z6812,Z2063,Z2063⟩,⟨(R Z2890 u88 88),Z7710,(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z4338⟩,⟨⟨Z1156,(R (R Z5459 u93 93) u112 112),Z1156,Z1156⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6986 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3267,(R Z4737 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,(R Z5504 u126 126),Z1194,Z1194⟩,⟨(R u109 Z2328 109),Z7086,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩,⟨⟨Z329,(R (R Z4921 u76 76) u84 84),Z329,Z329⟩,⟨Z1587,(R Z5831 u112 112),Z1587,Z1587⟩,⟨(R u113 Z2605 113),(R Z7423 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3722⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5047 u76 76) u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u45 Z1892 45),(R Z6480 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2815,(R Z7574 u88 88),Z2815,Z2815⟩,(R Z4062 u76 76)⟩,⟨⟨Z1065,(R (R Z5338 u84 84) u126 126),Z1065,Z1065⟩,⟨(R Z2099 u112 112),Z6870,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7793,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩,Z4420⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1226 u32 32),(R Z5541 u93 93),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7191,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3498⟩,⟨⟨Z353,(R (R Z4948 u76 76) u84 84),Z353,Z353⟩,⟨(R u96 (R (R Z1675 u80 80) u88 88) 96),Z5996,(R u96 (R (R Z1675 u80 80) u88 88) 96),(R u96 (R (R Z1675 u80 80) u88 88) 96)⟩,⟨(R u124 Z2671 124),Z7453,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3795⟩,⟨⟨(R Z774 u80 80),(R Z5211 u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1992 u70 70),(R Z6722 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2839,(R Z7635 u88 88),Z2839,Z2839⟩,Z4194⟩,⟨⟨Z1104,(R (R Z5403 u84 84) u112 112),Z1104,Z1104⟩,⟨Z2203,(R Z6935 u70 70),Z2203,Z2203⟩,(R u45 Z3115 45),(R (R Z4534 u93 93) u112 112)⟩⟩,⟨⟨⟨Z160,(R Z4845 u91 91),Z160,Z160⟩,⟨(R u26 Z1325 26),(R Z5676 u91 91),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u113 Z2513 113),Z7239,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3551⟩,⟨⟨Z369,(R Z4970 u76 76),Z369,Z369⟩,⟨Z1778,Z6160,Z1778,Z1778⟩,⟨(R u113 Z2726 113),Z7488,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3868⟩,⟨⟨(R u26 Z894 26),(R Z5260 u93 93),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z2051,Z6789,Z2051,Z2051⟩,⟨Z2858,(R Z7673 u88 88),Z2858,Z2858⟩,(R (R Z4268 u84 84) u91 91)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R (R Z5443 u91 91) u93 93),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u107 Z2234 107),(R Z6967 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3235,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4878 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1487,(R (R Z5738 u93 93) u112 112),Z1487,Z1487⟩,⟨(R u49 Z2531 49),Z7402,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3596⟩,⟨⟨(R u26 Z475 26),(R (R Z5005 u76 76) u93 93),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1853,(R Z6402 u88 88),Z1853,Z1853⟩,⟨Z2779,Z7521,Z2779,Z2779⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z988 u91 91),Z5309,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2067,(R Z6822 u88 88),Z2067,Z2067⟩,⟨Z2916,Z7732,Z2916,Z2916⟩,(R Z4350 u112 112)⟩,⟨⟨Z1160,Z5473,Z1160,Z1160⟩,⟨(R u45 Z2309 45),(R Z7004 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3295 124),(R Z4744 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4750 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1168,Z5482,Z1168,Z1168⟩,⟨(R u109 Z2315 109),(R Z7012 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨(R Z269 u14 14),(R Z4887 u126 126),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1519,Z5789,Z1519,Z1519⟩,⟨(R u113 Z2552 113),(R Z7411 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨(R u43 Z519 43),(R (R Z5024 u76 76) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1875,Z6426,Z1875,Z1875⟩,⟨(R Z2785 u126 126),Z7535,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4004 u91 91)⟩,⟨⟨Z996,(R Z5318 u84 84),Z996,Z996⟩,⟨Z2079,Z6838,Z2079,Z2079⟩,⟨(R u113 Z2937 113),Z7777,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4791 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1202,(R Z5526 u91 91),Z1202,Z1202⟩,⟨(R u45 Z2334 45),(R Z7117 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3388⟩,⟨⟨Z335,(R (R Z4932 u76 76) u112 112),Z335,Z335⟩,⟨Z1592,(R Z5853 u112 112),Z1592,Z1592⟩,⟨Z2626,(R Z7429 u88 88),Z2626,Z2626⟩,Z3758⟩,⟨⟨(R u78 Z716 78),(R (R Z5056 u76 76) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1944,Z6597,Z1944,Z1944⟩,⟨Z2821,Z7584,Z2821,Z2821⟩,(R (R Z4080 u76 76) u93 93)⟩,⟨⟨(R Z1093 u93 93),(R (R (R Z5361 u84 84) u91 91) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6889 u70 70) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7838,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩,(R (R Z4494 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4812,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),(R Z5575 u126 126),(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R u49 Z2491 49),Z7200,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3512⟩,⟨⟨(R u16 Z358 16),(R (R Z4955 u76 76) u93 93),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1731,(R Z6050 u70 70),Z1731,Z1731⟩,⟨(R u49 Z2688 49),Z7460,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3816⟩,⟨⟨(R u16 Z786 16),(R Z5220 u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z2006,Z6739,Z2006,Z2006⟩,⟨Z2844,(R Z7653 u88 88),Z2844,Z2844⟩,Z4224⟩,⟨⟨Z1109,(R Z5414 u84 84),Z1109,Z1109⟩,⟨(R u43 Z2213 43),(R Z6942 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3169,Z4592⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4854 u93 93) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R Z5693 u91 91) u112 112),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u113 Z2520 113),Z7258,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3570⟩,⟨⟨Z386,(R (R Z4977 u76 76) u126 126),Z386,Z386⟩,⟨Z1784,(R Z6304 u88 88),Z1784,Z1784⟩,⟨Z2754,Z7500,Z2754,Z2754⟩,Z3878⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z5267 u93 93),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z2056,Z6797,Z2056,Z2056⟩,⟨Z2867,Z7697,Z2867,Z2867⟩,(R (R Z4296 u84 84) u112 112)⟩,⟨⟨Z1149,(R Z5450 u91 91),Z1149,Z1149⟩,⟨Z2242,(R (R Z6974 u70 70) u88 88),Z2242,Z2242⟩,Z3258,(R Z4706 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4772 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1187,(R Z5494 u112 112),Z1187,Z1187⟩,⟨(R u109 Z2321 109),(R Z7033 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩,⟨⟨(R Z273 u14 14),Z4893,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1537 26),(R Z5818 u112 112),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2556 113),Z7416,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩,⟨⟨(R u107 Z556 107),(R (R Z5031 u76 76) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1883,Z6442,Z1883,Z1883⟩,⟨Z2796,Z7544,Z2796,Z2796⟩,(R Z4032 u112 112)⟩,⟨⟨Z1005,(R (R Z5322 u84 84) u112 112),Z1005,Z1005⟩,⟨Z2087,Z6852,Z2087,Z2087⟩,⟨(R u124 Z2975 124),Z7783,(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4378 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4797 u84 84) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1213,(R Z5531 u91 91),Z1213,Z1213⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7140,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3439⟩,⟨⟨Z346,(R (R Z4937 u76 76) u84 84),Z346,Z346⟩,⟨(R u96 Z1608 96),Z5859,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2651,(R Z7433 u88 88),Z2651,Z2651⟩,Z3762⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z5197 u84 84) u93 93),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1959,Z6620,Z1959,Z1959⟩,⟨Z2831,Z7604,Z2831,Z2831⟩,(R Z4100 u76 76)⟩,⟨⟨Z1097,(R (R Z5372 u84 84) u93 93),Z1097,Z1097⟩,⟨Z2175,(R (R Z6905 u70 70) u88 88),Z2175,Z2175⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7848,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩,(R (R Z4506 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4821 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1312 26),(R Z5580 u112 112),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u113 Z2506 113),Z7213,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3524⟩,⟨⟨(R u16 Z362 16),(R Z4960 u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1756,(R Z6066 u70 70),Z1756,Z1756⟩,⟨(R u113 Z2712 113),Z7474,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5247 u91 91) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2043,Z6779,Z2043,Z2043⟩,⟨Z2849,(R Z7657 u88 88),Z2849,Z2849⟩,(R Z4246 u126 126)⟩,⟨⟨Z1113,Z5422,Z1113,Z1113⟩,⟨(R u43 Z2225 43),(R Z6950 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3181,(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4868,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1383 u28 28),(R (R Z5701 u91 91) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2524 49),Z7270,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3577⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4996 u76 76) u91 91),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u107 Z1819 107),Z6334,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2760,(R Z7506 u88 88),Z2760,Z2760⟩,Z3882⟩,⟨⟨Z958,(R Z5290 u126 126),Z958,Z958⟩,⟨Z2060,Z6805,Z2060,Z2060⟩,⟨Z2878,Z7704,Z2878,Z2878⟩,(R Z4324 u91 91)⟩,⟨⟨Z1153,(R Z5456 u93 93),Z1153,Z1153⟩,⟨(R u43 Z2249 43),(R (R Z6980 u70 70) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3263,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4779 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1191,(R Z5499 u112 112),Z1191,Z1191⟩,⟨(R u109 Z2325 109),(R Z7070 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨Z321,(R Z4899 u126 126),Z321,Z321⟩,⟨Z1584,Z5827,Z1584,Z1584⟩,⟨(R u49 Z2579 49),Z7420,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3713⟩,⟨⟨Z618,(R (R Z5042 u76 76) u112 112),Z618,Z618⟩,⟨Z1887,(R Z6464 u88 88),Z1887,Z1887⟩,⟨Z2807,(R Z7569 u88 88),Z2807,Z2807⟩,(R Z4056 u76 76)⟩,⟨⟨Z1044,(R (R Z5328 u84 84) u91 91),Z1044,Z1044⟩,⟨(R Z2096 u112 112),Z6862,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u43 Z3018 43),Z7790,(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4802 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1223 u32 32),(R (R Z5537 u93 93) u112 112),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7149,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3491⟩,⟨⟨Z350,(R (R Z4944 u76 76) u84 84),Z350,Z350⟩,⟨(R u96 Z1655 96),Z5972,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2660,Z7440,Z2660,Z2660⟩,Z3769⟩,⟨⟨Z750,(R Z5207 u84 84),Z750,Z750⟩,⟨Z1981,(R Z6717 u70 70),Z1981,Z1981⟩,⟨Z2836,Z7628,Z2836,Z2836⟩,(R (R Z4116 u76 76) u126 126)⟩,⟨⟨Z1101,(R Z5393 u84 84),Z1101,Z1101⟩,⟨Z2200,(R Z6932 u70 70),Z2200,Z2200⟩,(R u124 Z3099 124),(R Z4520 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4841 u91 91),Z141,Z141⟩,⟨(R u26 Z1316 26),(R (R (R Z5658 u91 91) u93 93) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u113 Z2510 113),(R Z7229 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3546⟩,⟨⟨Z366,(R Z4965 u76 76),Z366,Z366⟩,⟨Z1772,Z6118,Z1772,Z1772⟩,⟨(R u113 Z2719 113),Z7483,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5256 u91 91) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2048,Z6785,Z2048,Z2048⟩,⟨Z2853,(R Z7664 u88 88),Z2853,Z2853⟩,(R Z4256 u84 84)⟩,⟨⟨Z1128,Z5427,Z1128,Z1128⟩,⟨(R u107 Z2229 107),(R Z6962 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3220,(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4874 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1471,(R Z5726 u93 93),Z1471,Z1471⟩,⟨(R u49 Z2528 49),Z7292,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3591⟩,⟨⟨(R u65 Z440 65),(R (R Z5001 u76 76) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1837,(R Z6356 u88 88),Z1837,Z1837⟩,⟨Z2772,Z7514,Z2772,Z2772⟩,Z3886⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z5305 u112 112) u126 126),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2064,(R Z6818 u88 88),Z2064,Z2064⟩,⟨(R Z2891 u88 88),Z7711,(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z4340⟩,⟨⟨Z1157,(R Z5460 u93 93),Z1157,Z1157⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6988 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3272,(R (R Z4739 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4784 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1195 u88 88),(R Z5508 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2329,Z7087,Z2329,Z2329⟩,Z3375⟩,⟨⟨Z331,(R Z4922 u76 76),Z331,Z331⟩,⟨Z1588,(R Z5833 u126 126),Z1588,Z1588⟩,⟨(R u113 Z2612 113),(R Z7425 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3733⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z5049 u76 76) u112 112) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u109 Z1918 109),(R Z6484 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2817,(R Z7576 u88 88),Z2817,Z2817⟩,(R Z4064 u76 76)⟩,⟨⟨Z1067,(R Z5339 u84 84),Z1067,Z1067⟩,⟨(R Z2100 u112 112),Z6871,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u107 Z3037 107),Z7795,(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R (R Z4472 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4807,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1227 u32 32),Z5560,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7193,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3500⟩,⟨⟨Z354,(R (R (R Z4950 u76 76) u84 84) u126 126),Z354,Z354⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6008,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2677 u84 84),Z7455,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3799⟩,⟨⟨(R Z775 u80 80),Z5213,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1993 u70 70),(R Z6725 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2840,(R Z7639 u88 88),Z2840,Z2840⟩,Z4196⟩,⟨⟨Z1105,(R (R Z5408 u84 84) u112 112),Z1105,Z1105⟩,⟨Z2204,(R Z6937 u70 70),Z2204,Z2204⟩,(R u45 Z3121 45),(R (R Z4536 u93 93) u112 112)⟩⟩,⟨⟨⟨Z161,(R (R Z4847 u91 91) u126 126),Z161,Z161⟩,⟨(R u26 Z1326 26),(R Z5681 u91 91),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u113 Z2515 113),Z7240,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3563⟩,⟨⟨(R u16 Z370 16),(R Z4971 u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1779,Z6182,Z1779,Z1779⟩,⟨Z2734,(R Z7489 u88 88),Z2734,Z2734⟩,Z3873⟩,⟨⟨(R u26 Z898 26),(R Z5261 u93 93),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z2052,Z6790,Z2052,Z2052⟩,⟨Z2859,(R Z7674 u88 88),Z2859,Z2859⟩,(R (R Z4270 u84 84) u93 93)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z5446 u91 91),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u107 Z2238 107),(R Z6969 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3236,(R (R Z4701 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1488,(R (R Z5743 u93 93) u112 112),Z1488,Z1488⟩,⟨(R u49 Z2532 49),Z7403,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3606⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5007 u76 76) u93 93) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1856,(R Z6404 u88 88),Z1856,Z1856⟩,⟨(R Z2781 u126 126),Z7531,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3984⟩,⟨⟨Z990,(R Z5312 u126 126),Z990,Z990⟩,⟨Z2068,(R Z6823 u88 88),Z2068,Z2068⟩,⟨(R u113 Z2921 113),Z7771,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4352 u112 112)⟩,⟨⟨Z1163,Z5474,Z1163,Z1163⟩,⟨(R u45 Z2311 45),(R Z7005 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 (R u96 Z3297 96) 124),(R Z4745 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21143 ok21143)
