import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33212 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197939) (lf 16244131530812) (lf 3589)) (node (lf 24874666633) (lf 17475986548766) (lf 24874666633) (lf 24874666633)) (node (lf 33849917) (lf 14044575602752) (lf 33849917) (lf 33849917)) (node (lf 28627557) (lf 8598474896476174) (lf 28627557) (lf 28627557))) (node (node (lf 52761221) (lf 209251) (lf 52761221) (lf 52761221)) (node (lf 14911036943) (lf 8948810281147432) (lf 14911036943) (lf 14911036943)) (node (lf 31329723081) (lf 28357195790) (lf 31329723081) (lf 31329723081)) (node (lf 121453) (lf 7330466055086116) (lf 121453) (lf 121453))) (node (node (lf 55913107) (lf 13766486691880) (lf 55913107) (lf 55913107)) (node (lf 8527424342803602) (lf 8949635451745324) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253883081) (lf 31733897276) (lf 30253883081) (lf 30253883081)) (node (lf 30729779) (lf 16377544472614) (lf 30729779) (lf 30729779))) (node (node (lf 5262036981152760836) (lf 15420585984076) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25818393768) (lf 15418957791284) (lf 25818393768) (lf 25818393768)) (node (lf 128733) (lf 8597237140579336) (lf 128733) (lf 128733)) (node (lf 6849983639568037948) (lf 15966568216624) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 99975) (lf 220475) (lf 16799526607932) (lf 99975)) (node (lf 5372024291182269986) (lf 7190827272011806) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 100933) (lf 17480549988416) (lf 100933) (lf 100933)) (node (lf 62245541) (lf 11427313110036) (lf 62245541) (lf 62245541))) (node (node (lf 88715) (lf 205711) (lf 88715) (lf 88715)) (node (lf 32124526247) (lf 7261197358891048) (lf 32124526247) (lf 32124526247)) (node (lf 8247326714725514) (lf 15972892200996) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074804271) (lf 22027991076) (lf 17074804271) (lf 17074804271))) (node (node (lf 48574101) (lf 14044991363118) (lf 48574101) (lf 48574101)) (node (lf 15718443541) (lf 14591647066156) (lf 15718443541) (lf 15718443541)) (node (lf 32941386389) (lf 16799286225004) (lf 32941386389) (lf 32941386389)) (node (lf 6705727163172169780) (lf 7330466860392490) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 5299825683971458054) (lf 30115952736) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740173365) (lf 34124394548) (lf 8740173365) (lf 8740173365)) (node (lf 32815701) (lf 8316999112361992) (lf 32815701) (lf 32815701)) (node (lf 17347441249) (lf 8317829114798128) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 43324037) (lf 209221) (lf 9023443391535172) (lf 43324037)) (node (lf 88621) (lf 8950870523287582) (lf 88621) (lf 88621)) (node (lf 8036632797480068) (lf 27412983884) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64872167) (lf 16375128553492) (lf 64872167) (lf 64872167))) (node (node (lf 27829026447) (lf 213919) (lf 27829026447) (lf 27829026447)) (node (lf 12869161) (lf 7895478133890088) (lf 12869161) (lf 12869161)) (node (lf 31867640517) (lf 28364536874) (lf 31867640517) (lf 31867640517)) (node (lf 62758575) (lf 8317827504185380) (lf 62758575) (lf 62758575))) (node (node (lf 79499) (lf 51179572) (lf 79499) (lf 79499)) (node (lf 5588619561984091174) (lf 8949635720180782) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 111255) (lf 6907425195051016) (lf 111255) (lf 111255)) (node (lf 64868023) (lf 16790399776810) (lf 64868023) (lf 64868023))) (node (node (lf 7661178405) (lf 8948396622106654) (lf 7661178405) (lf 7661178405)) (node (lf 8740697631) (lf 14180672379958) (lf 8740697631) (lf 8740697631)) (node (lf 115297) (lf 11289069373454) (lf 115297) (lf 115297)) (node (lf 207763) (lf 23907039282) (lf 207763) (lf 207763)))) (node (node (node (lf 43848327) (lf 210263) (lf 43848327) (lf 43848327)) (node (lf 62216875) (lf 6767241756432424) (lf 62216875) (lf 62216875)) (node (lf 14114132489) (lf 15346490689544) (lf 14114132489) (lf 14114132489)) (node (lf 61182633) (lf 8596416264948772) (lf 61182633) (lf 61182633))) (node (node (lf 41521) (lf 13424767036446) (lf 41521) (lf 41521)) (node (lf 91699) (lf 8948810818018348) (lf 91699) (lf 91699)) (node (lf 8389164252630158) (lf 16247773255728) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 62247633) (lf 6274935152992294) (lf 62247633) (lf 62247633))) (node (node (lf 15277104901262) (lf 14044996081728) (lf 15277104901262) (lf 15277104901262)) (node (lf 8739122741) (lf 8952247060316206) (lf 8739122741) (lf 8739122741)) (node (lf 31769177) (lf 11700580930568) (lf 31769177) (lf 31769177)) (node (lf 33355379) (lf 8601227433662506) (lf 33355379) (lf 33355379))) (node (node (lf 14107828777) (lf 6767377853209630) (lf 14107828777) (lf 14107828777)) (node (lf 17062194719) (lf 14181209250874) (lf 17062194719) (lf 17062194719)) (node (lf 120549) (lf 9019312975142926) (lf 120549) (lf 120549)) (node (lf 208165) (lf 16792278826040) (lf 208165) (lf 208165))))) (node (node (node (node (lf 5639) (lf 214325) (lf 15970863194172) (lf 5639)) (node (lf 31321318057) (lf 7893827524258846) (lf 31321318057) (lf 31321318057)) (node (lf 5769115597764849712) (lf 14182013508672) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 30726757) (lf 8600948797657102) (lf 30726757) (lf 30726757))) (node (node (lf 11279883) (lf 204137) (lf 11279883) (lf 11279883)) (node (lf 8468059663) (lf 22580062248) (lf 8468059663) (lf 8468059663)) (node (lf 8177645701663940) (lf 14522665423892) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12815647313021004) (lf 9019315927932964) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 77335) (lf 14182429793324) (lf 77335) (lf 77335)) (node (lf 15718443571) (lf 7472304129867820) (lf 15718443571) (lf 15718443571)) (node (lf 59089613) (lf 32807643196) (lf 59089613) (lf 59089613)) (node (lf 64349875) (lf 16789862906918) (lf 64349875) (lf 64349875))) (node (node (lf 5263726381305709572) (lf 14596229081166) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8202774059) (lf 26876088372) (lf 8202774059) (lf 8202774059)) (node (lf 108235) (lf 9019861925654536) (lf 108235) (lf 108235)) (node (lf 6886012574028586078) (lf 17615841949744) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 83603) (lf 201023) (lf 16798721298494) (lf 83603)) (node (lf 25144679083) (lf 13215377424414) (lf 25144679083) (lf 25144679083)) (node (lf 5840189336935760900) (lf 7895482428857416) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8601235784829092) (lf 8315626333429780) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 105133) (lf 205173) (lf 105133) (lf 105133)) (node (lf 32123999887) (lf 13216720650280) (lf 32123999887) (lf 32123999887)) (node (lf 14654151237) (lf 17620549042212) (lf 14654151237) (lf 14654151237)) (node (lf 12886153764588590) (lf 16239836559396) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 56980117) (lf 15419380908078) (lf 56980117) (lf 56980117)) (node (lf 15717386773) (lf 23118016556) (lf 15717386773) (lf 15717386773)) (node (lf 8600134121530516) (lf 5780013451320328) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32946899156) (lf 9019316733239338) (lf 32946899156) (lf 32946899156))) (node (node (lf 31050257063) (lf 51181688) (lf 31050257063) (lf 31050257063)) (node (lf 16793237045) (lf 8949636793922614) (lf 16793237045) (lf 16793237045)) (node (lf 115421) (lf 8599298724896776) (lf 115421) (lf 115421)) (node (lf 17346916929) (lf 8600953361059888) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 100997) (lf 218441) (lf 9023170124238928) (lf 100997)) (node (lf 8199099941) (lf 7895889108576286) (lf 8199099941) (lf 8199099941)) (node (lf 60658375) (lf 8952251355283534) (lf 60658375) (lf 60658375)) (node (lf 8671741968485542) (lf 17612083854356) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14179607584394) (lf 210303) (lf 14179607584394) (lf 14179607584394)) (node (lf 17064489) (lf 15415743922216) (lf 17064489) (lf 17064489)) (node (lf 8318658068976836) (lf 16246161070122) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8953285932850350) (lf 8389845516341284) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 49102491) (lf 14182432414774) (lf 49102491) (lf 49102491)) (node (lf 24878343831) (lf 7894516866514990) (lf 24878343831) (lf 24878343831)) (node (lf 114375) (lf 8385168833792008) (lf 114375) (lf 114375)) (node (lf 17345866297) (lf 16790399777834) (lf 17345866297) (lf 17345866297))) (node (node (lf 6587436553) (lf 6556134180149278) (lf 6587436553) (lf 6587436553)) (node (lf 17062723127) (lf 15417622970422) (lf 17062723127) (lf 17062723127)) (node (lf 15491736383696) (lf 9018488341415950) (lf 15491736383696) (lf 15491736383696)) (node (lf 206089) (lf 16241715608626) (lf 206089) (lf 206089)))) (node (node (node (lf 52240007) (lf 212315) (lf 52240007) (lf 52240007)) (node (lf 62216869) (lf 11842331105320) (lf 62216869) (lf 62216869)) (node (lf 5912387943877872648) (lf 15349175054344) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28628523) (lf 11704338502692) (lf 28628523) (lf 28628523))) (node (node (lf 39660179) (lf 13770109259806) (lf 39660179) (lf 39660179)) (node (lf 5514450355327091730) (lf 13766999697452) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 13040393805) (lf 17622163324978) (lf 13040393805) (lf 13040393805)) (node (lf 62235313) (lf 9019316196368422) (lf 62235313) (lf 62235313))) (node (node (lf 49729) (lf 15418975371328) (lf 49729) (lf 49729)) (node (lf 16255315497) (lf 12806265531444) (lf 16255315497) (lf 16255315497)) (node (lf 111317) (lf 8315212405953544) (lf 111317) (lf 111317)) (node (lf 66975419) (lf 9023989657692202) (lf 66975419) (lf 66975419))) (node (node (lf 24874667685) (lf 11978426833950) (lf 24874667685) (lf 24874667685)) (node (lf 8740698681) (lf 8952248670928954) (lf 8740698681) (lf 8740698681)) (node (lf 120551) (lf 8597650262749198) (lf 120551) (lf 120551)) (node (lf 204071) (lf 9023166903013432) (lf 204071) (lf 204071))))) (node (node (node (node (lf 69253) (lf 217399) (lf 17620136927292) (lf 69253)) (node (lf 8175442375036068) (lf 6768202486936606) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 67207864) (lf 14594330372160) (lf 67207864) (lf 67207864)) (node (lf 30722597) (lf 6203739358644244) (lf 30722597) (lf 30722597))) (node (node (lf 79499) (lf 200045) (lf 79499) (lf 79499)) (node (lf 14914706983) (lf 7893828866436136) (lf 14914706983) (lf 14914706983)) (node (lf 8177645701663880) (lf 14523474927652) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12815647311435820) (lf 9019453366887460) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 77447) (lf 15419380383788) (lf 77447) (lf 77447)) (node (lf 7126927893) (lf 7472853885685804) (lf 7126927893) (lf 7126927893)) (node (lf 109267) (lf 34418262076) (lf 109267) (lf 109267)) (node (lf 125557) (lf 9023164487094310) (lf 125557) (lf 125557))) (node (node (lf 8033879178167428) (lf 17482447125582) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25145726619) (lf 17482429013044) (lf 25145726619) (lf 25145726619)) (node (lf 104091) (lf 15961199507464) (lf 104091) (lf 104091)) (node (lf 17626477227230) (lf 16791205084208) (lf 17626477227230) (lf 17626477227230)))) (node (node (node (lf 5509637) (lf 213313) (lf 16799526607934) (lf 5509637)) (node (lf 31590275755) (lf 7895064474849310) (lf 31590275755) (lf 31590275755)) (node (lf 28641168005) (lf 8952250549977160) (lf 28641168005) (lf 28641168005)) (node (lf 27577927) (lf 9019451219403796) (lf 27577927) (lf 27577927))) (node (node (lf 20725263) (lf 214393) (lf 20725263) (lf 20725263)) (node (lf 8385998717799566) (lf 7895065817026600) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 54893259) (lf 28363487270) (lf 54893259) (lf 54893259)) (node (lf 66969323) (lf 16239836560420) (lf 66969323) (lf 66969323))) (node (node (lf 29039340692) (lf 24470383668) (lf 29039340692) (lf 29039340692)) (node (lf 7664854567) (lf 13217510221870) (lf 7664854567) (lf 7664854567)) (node (lf 60999) (lf 8594763239398408) (lf 60999) (lf 60999)) (node (lf 33354359) (lf 8316179042037802) (lf 33354359) (lf 33354359))) (node (node (lf 31052353159) (lf 6415121812836382) (lf 31052353159) (lf 31052353159)) (node (lf 16794286637) (lf 7894517940256822) (lf 16794286637) (lf 16794286637)) (node (lf 49759) (lf 9023160460562440) (lf 49759) (lf 49759)) (node (lf 67501761) (lf 8601365677923376) (lf 67501761) (lf 67501761)))) (node (node (node (lf 69127) (lf 213327) (lf 9023448223373416) (lf 69127)) (node (lf 14642600485) (lf 15414401744926) (lf 14642600485) (lf 14642600485)) (node (lf 60657287) (lf 15421649502292) (lf 60657287) (lf 60657287)) (node (lf 12673603213496360) (lf 9023986704902164) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 12852745) (lf 217471) (lf 12852745) (lf 12852745)) (node (lf 46489261) (lf 17477328762920) (lf 46489261) (lf 46489261)) (node (lf 6020121941324106766) (lf 17620550615082) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62773937) (lf 8601226628356132) (lf 62773937) (lf 62773937))) (node (node (lf 113301) (lf 13426116558906) (lf 113301) (lf 113301)) (node (lf 24608853655) (lf 8950597792862254) (lf 24608853655) (lf 24608853655)) (node (lf 102039) (lf 11425702497288) (lf 102039) (lf 102039)) (node (lf 6777925770117435448) (lf 8317003675764778) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 14103629321) (lf 7259821627168798) (lf 14103629321) (lf 14103629321)) (node (lf 8471211567) (lf 17479207811126) (lf 8471211567) (lf 8471211567)) (node (lf 52837) (lf 11701385712654) (lf 52837) (lf 52837)) (node (lf 206101) (lf 24712345656) (lf 206101) (lf 206101)))) (node (node (node (lf 70153) (lf 213345) (lf 70153) (lf 70153)) (node (lf 8468586027) (lf 6556272961281064) (lf 8468586027) (lf 8468586027)) (node (lf 31327621831) (lf 15352396292104) (lf 31327621831) (lf 31327621831)) (node (lf 62248651) (lf 8315216164049956) (lf 62248651) (lf 62248651))) (node (node (lf 47003283) (lf 15415081746462) (lf 47003283) (lf 47003283)) (node (lf 5516420955310408722) (lf 17477865596972) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 25469519) (lf 58489916) (lf 25469519) (lf 25469519)) (node (lf 67478193) (lf 12666679619622) (lf 67478193) (lf 67478193))) (node (node (lf 26147) (lf 26222852160) (lf 26147) (lf 26147)) (node (lf 16257413673) (lf 15417615608884) (lf 16257413673) (lf 16257413673)) (node (lf 63069) (lf 6908249828777992) (lf 63069) (lf 63069)) (node (lf 16809519725) (lf 12668021796912) (lf 16809519725) (lf 16809519725))) (node (node (lf 23800925833) (lf 13215362738206) (lf 23800925833) (lf 23800925833)) (node (lf 8740696625) (lf 7895069038252096) (lf 8740696625) (lf 8740696625)) (node (lf 124651) (lf 14312731080718) (lf 124651) (lf 124651)) (node (lf 199979) (lf 27938290748) (lf 199979) (lf 199979))))) (node (node (node (node (lf 99973) (lf 201017) (lf 17623358165052) (lf 99973)) (node (lf 8175442375035016) (lf 12803060560926) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 35395) (lf 15418965147712) (lf 35395) (lf 35395)) (node (lf 61196997) (lf 8314801699702804) (lf 61196997) (lf 61196997))) (node (node (lf 44899979) (lf 197999) (lf 44899979) (lf 44899979)) (node (lf 23802500775) (lf 7894103744345128) (lf 23802500775) (lf 23802500775)) (node (lf 54368971) (lf 29973575716) (lf 54368971) (lf 54368971)) (node (lf 62245549) (lf 8316178236731428) (lf 62245549) (lf 62245549))) (node (node (lf 41758343) (lf 26217609260) (lf 41758343) (lf 41758343)) (node (lf 8202250773) (lf 7895341231806508) (lf 8202250773) (lf 8202250773)) (node (lf 109141) (lf 17622168043588) (lf 109141) (lf 109141)) (node (lf 16808995413) (lf 6486041923969066) (lf 16808995413) (lf 16808995413))) (node (node (lf 7394316839) (lf 17483252431956) (lf 7394316839) (lf 7394316839)) (node (lf 33603544218) (lf 30096277556) (lf 33603544218) (lf 33603544218)) (node (lf 25475669) (lf 17610473240584) (lf 25475669) (lf 25475669)) (node (lf 131713) (lf 8317004481071152) (lf 131713) (lf 131713)))) (node (node (node (lf 18098693) (lf 198981) (lf 8599306777960516) (lf 18098693)) (node (lf 8245948290520738) (lf 7473126884546590) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8036632798268098) (lf 7895895282591820) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27037223) (lf 13488899520532) (lf 27037223) (lf 27037223))) (node (node (lf 27829018251) (lf 199555) (lf 27829018251) (lf 27829018251)) (node (lf 90673) (lf 7895340694935592) (lf 90673) (lf 90673)) (node (lf 31864494789) (lf 14523744937002) (lf 31864494789) (lf 31864494789)) (node (lf 62770895) (lf 7331840444631076) (lf 62770895) (lf 62770895))) (node (node (lf 79387) (lf 27700010036) (lf 79387) (lf 79387)) (node (lf 8470160935) (lf 7471617203530798) (lf 8470160935) (lf 8470160935)) (node (lf 111315) (lf 5992631513925640) (lf 111315) (lf 111315)) (node (lf 66973427) (lf 14316489177130) (lf 66973427) (lf 66973427))) (node (node (lf 8104935117636742) (lf 7259546749259806) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 11126791401141292) (lf 7895067696074806) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 115423) (lf 5851894829828110) (lf 115423) (lf 115423)) (node (lf 199555) (lf 8175442626375730) (lf 199555) (lf 199555)))) (node (node (node (lf 18616839) (lf 212309) (lf 18616839) (lf 18616839)) (node (lf 46488235) (lf 17475986585630) (lf 46488235) (lf 46488235)) (node (lf 14112034313) (lf 17484844953696) (lf 14112034313) (lf 14112034313)) (node (lf 61198025) (lf 11429461117988) (lf 61198025) (lf 61198025))) (node (node (lf 21258767) (lf 13423424854046) (lf 21258767) (lf 21258767)) (node (lf 46488233) (lf 7259960945171500) (lf 46488233) (lf 46488233)) (node (lf 32132404879) (lf 29976722480) (lf 32132404879) (lf 32132404879)) (node (lf 67493585) (lf 6204154091426854) (lf 67493585) (lf 67493585))) (node (node (lf 5155429569463331854) (lf 26221277242) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16929735402646) (lf 14179598638126) (lf 16929735402646) (lf 16929735402646)) (node (lf 25473621) (lf 8385306272746504) (lf 25473621) (lf 25473621)) (node (lf 128635) (lf 9021515756511274) (lf 128635) (lf 128635))) (node (node (lf 7661177353) (lf 11840988928030) (lf 7661177353) (lf 7661177353)) (node (lf 17062196783) (lf 13219135520826) (lf 17062196783) (lf 17062196783)) (node (lf 58983) (lf 12113702576142) (lf 58983) (lf 58983)) (node (lf 199973) (lf 16242520913976) (lf 199973) (lf 199973)))) (node (node (node (lf 44372615) (lf 220075) (lf 44372615) (lf 44372615)) (node (lf 6589009423) (lf 7259960408300584) (lf 6589009423) (lf 6589009423)) (node (lf 31327621829) (lf 16795907975176) (lf 31327621829) (lf 31327621829)) (node (lf 62772907) (lf 6486041118662692) (lf 62772907) (lf 62772907))) (node (node (lf 9716666117399556) (lf 26213939230) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 12806297306258) (lf 6768204365984812) (lf 12806297306258) (lf 12806297306258)) (node (lf 25469513) (lf 29985120316) (lf 25469513) (lf 25469513)) (node (lf 17624191836336) (lf 13491315439654) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 91811) (lf 14183106911304) (lf 91811) (lf 91811)) (node (lf 25952612009) (lf 24997033012) (lf 25952612009) (lf 25952612009)) (node (lf 6237280849675981850) (lf 8597099701624840) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 16807942717) (lf 9019867294363696) (lf 16807942717) (lf 16807942717))) (node (node (lf 31317118601) (lf 14589757515806) (lf 31317118601) (lf 31317118601)) (node (lf 8740172337) (lf 7262025213843520) (lf 8740172337) (lf 8740172337)) (node (lf 124579) (lf 16786641680398) (lf 124579) (lf 124579)) (node (lf 216367) (lf 32779566140) (lf 216367) (lf 216367)))))) (node (node (node (node (node (lf 5637) (lf 199987) (lf 16381571008572) (lf 5637)) (node (lf 31321313957) (lf 6556821374921758) (lf 31321313957) (lf 31321313957)) (node (lf 17068593) (lf 8950875086690368) (lf 17068593) (lf 17068593)) (node (lf 30724709) (lf 8317824551395342) (lf 30724709) (lf 30724709))) (node (node (lf 52777609) (lf 199017) (lf 52777609) (lf 52777609)) (node (lf 8468059687) (lf 13216704915496) (lf 8468059687) (lf 8468059687)) (node (lf 29180138121) (lf 29967808526) (lf 29180138121) (lf 29180138121)) (node (lf 16805844525) (lf 8174890991509540) (lf 16805844525) (lf 16805844525))) (node (node (lf 76421) (lf 14182428744744) (lf 76421) (lf 76421)) (node (lf 8202250803) (lf 7050091661656108) (lf 8202250803) (lf 8202250803)) (node (lf 54894281) (lf 31999188028) (lf 54894281) (lf 54894281)) (node (lf 6669628066400871474) (lf 16789862905894) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 5263726381306497570) (lf 15420594372684) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 95803) (lf 25801293876) (lf 95803) (lf 95803)) (node (lf 113307) (lf 12662653087752) (lf 113307) (lf 113307)) (node (lf 6849983638762731580) (lf 16241447172144) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 75403) (lf 198973) (lf 17624163474492) (lf 75403)) (node (lf 5372023466279846922) (lf 7261196016713758) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 11428729413) (lf 7895344989902920) (lf 11428729413) (lf 11428729413)) (node (lf 64342725) (lf 9018901463585812) (lf 64342725) (lf 64342725))) (node (node (lf 105099) (lf 209263) (lf 105099) (lf 105099)) (node (lf 32124526223) (lf 7472303592996904) (lf 32124526223) (lf 32124526223)) (node (lf 105037) (lf 16246159497252) (lf 105037) (lf 105037)) (node (lf 14925209135) (lf 13491047004196) (lf 14925209135) (lf 14925209135))) (node (node (lf 48574089) (lf 14182430317614) (lf 48574089) (lf 48574089)) (node (lf 8201194005) (lf 15416279744556) (lf 8201194005) (lf 8201194005)) (node (lf 32939281045) (lf 17623916806252) (lf 32939281045) (lf 32939281045)) (node (lf 32946899156) (lf 8174891796815914) (lf 32946899156) (lf 32946899156))) (node (node (lf 5299825684776764422) (lf 17484854656096) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740173357) (lf 34124396596) (lf 8740173357) (lf 8740173357)) (node (lf 32815693) (lf 8177086256685064) (lf 32815693) (lf 32815693)) (node (lf 17347441217) (lf 8599304093605936) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 51712645) (lf 211273) (lf 9023580830489668) (lf 51712645)) (node (lf 6588487205) (lf 14177450105886) (lf 6588487205) (lf 6588487205)) (node (lf 101959) (lf 17482160601164) (lf 101959) (lf 101959)) (node (lf 62770855) (lf 16787446986772) (lf 62770855) (lf 62770855))) (node (node (lf 11978432910470) (lf 215421) (lf 11978432910470) (lf 11978432910470)) (node (lf 17064495) (lf 8951009304419368) (lf 17064495) (lf 17064495)) (node (lf 58038981) (lf 14526160865322) (lf 58038981) (lf 58038981)) (node (lf 34288293551) (lf 8599302482993188) (lf 34288293551) (lf 34288293551))) (node (node (lf 95899) (lf 42793012) (lf 95899) (lf 95899)) (node (lf 5588619561984091158) (lf 7050091930091566) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108231) (lf 7329637663262728) (lf 108231) (lf 108231)) (node (lf 17487962426550) (lf 17615036643370) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 5513169417) (lf 6133921711937566) (lf 5513169417) (lf 5513169417)) (node (lf 17062723131) (lf 7895892329801782) (lf 17062723131) (lf 17062723131)) (node (lf 33866321) (lf 7329638468569102) (lf 33866321) (lf 33866321)) (node (lf 209815) (lf 16241715607602) (lf 209815) (lf 209815)))) (node (node (node (lf 52236935) (lf 213335) (lf 52236935) (lf 52236935)) (node (lf 46488229) (lf 7470929203451944) (lf 46488229) (lf 46488229)) (node (lf 14116229641) (lf 15346759126024) (lf 14116229641) (lf 14116229641)) (node (lf 16042568028328) (lf 9018628733160484) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 75283) (lf 13425303909406) (lf 75283) (lf 75283)) (node (lf 7933291059) (lf 12530044397612) (lf 7933291059) (lf 7933291059)) (node (lf 8389164117101710) (lf 16795918460976) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62247601) (lf 12116923801638) (lf 62247601) (lf 62247601))) (node (node (lf 33311) (lf 14182024780864) (lf 33311) (lf 33311)) (node (lf 7664855593) (lf 23386452014) (lf 7664855593) (lf 7664855593)) (node (lf 31765065) (lf 6907837511914504) (lf 31765065) (lf 31765065)) (node (lf 33355323) (lf 9023439901874218) (lf 33355323) (lf 33355323))) (node (node (lf 14105727497) (lf 7048852832017438) (lf 14105727497) (lf 14105727497)) (node (lf 17062190623) (lf 7895892866672698) (lf 17062190623) (lf 17062190623)) (node (lf 124645) (lf 6486175604827150) (lf 124645) (lf 124645)) (node (lf 197927) (lf 9020693001832504) (lf 197927) (lf 197927))))) (node (node (node (node (lf 9735) (lf 210231) (lf 16245742149692) (lf 9735)) (node (lf 31319216777) (lf 12528182651934) (lf 31319216777) (lf 31319216777)) (node (lf 34544644785) (lf 14182014557248) (lf 34544644785) (lf 34544644785)) (node (lf 28625477) (lf 8601223675566094) (lf 28625477) (lf 28625477))) (node (node (lf 11286027) (lf 207209) (lf 11286027) (lf 11286027)) (node (lf 14914706987) (lf 22581110824) (lf 14914706987) (lf 14914706987)) (node (lf 7614145052117128) (lf 15346766466084) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12815647313020972) (lf 6486178557617188) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 14433815) (lf 14591657289772) (lf 14433815) (lf 14433815)) (node (lf 8201201189) (lf 7894516598079532) (lf 8201201189) (lf 8201201189)) (node (lf 59089609) (lf 34393335356) (lf 59089609) (lf 59089609)) (node (lf 64874163) (lf 9020690585913382) (lf 64874163) (lf 64874163))) (node (node (lf 30781297317) (lf 15420862808142) (lf 30781297317) (lf 30781297317)) (node (lf 8471209515) (lf 15420568410164) (lf 8471209515) (lf 8471209515)) (node (lf 128723) (lf 18269894664) (lf 128723) (lf 128723)) (node (lf 6886012574028577854) (lf 13492657617968) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 99987) (lf 205119) (lf 17623358165054) (lf 99987)) (node (lf 23533541003) (lf 13215378472990) (lf 23533541003) (lf 23533541003)) (node (lf 28642218693) (lf 7895894745720904) (lf 28642218693) (lf 28642218693)) (node (lf 118375) (lf 6486176410133524) (lf 118375) (lf 118375))) (node (node (lf 27425576068) (lf 203659) (lf 27425576068) (lf 27425576068)) (node (lf 32123997839) (lf 8950047231737896) (lf 32123997839) (lf 32123997839)) (node (lf 11687544482993220) (lf 17622159654948) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 12885122300288046) (lf 16377276037156) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 56980105) (lf 26218131502) (lf 56980105) (lf 56980105)) (node (lf 5552520258781464596) (lf 17477865631788) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 45639) (lf 6202225919532040) (lf 45639) (lf 45639)) (node (lf 32946899156) (lf 12254899627050) (lf 32946899156) (lf 32946899156))) (node (node (lf 24607805063) (lf 6063278089326622) (lf 24607805063) (lf 24607805063)) (node (lf 16793237037) (lf 7050093003833398) (lf 16793237037) (lf 16793237037)) (node (lf 58043085) (lf 9021511193108488) (lf 58043085) (lf 58043085)) (node (lf 17346904641) (lf 9023165829271600) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 43330181) (lf 212301) (lf 9023445002147920) (lf 43330181)) (node (lf 14641550885) (lf 14589766969374) (lf 14641550885) (lf 14641550885)) (node (lf 52792967) (lf 27681419342) (lf 52792967) (lf 52792967)) (node (lf 119401) (lf 8598475701782548) (lf 119401) (lf 119401))) (node (node (lf 14179607584390) (lf 211867) (lf 14179607584390) (lf 14179607584390)) (node (lf 10700453750265896) (lf 8952246255009832) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 106063) (lf 16247771682858) (lf 106063) (lf 106063)) (node (lf 62773993) (lf 8600951750447140) (lf 62773993) (lf 62773993))) (node (node (lf 49100435) (lf 15417633194038) (lf 49100435) (lf 49100435)) (node (lf 33200369331) (lf 13217524908078) (lf 33200369331) (lf 33200369331)) (node (lf 126687) (lf 8596275067897864) (lf 126687) (lf 126687)) (node (lf 16271069753) (lf 17615036644394) (lf 16271069753) (lf 16271069753))) (node (node (lf 14105727527) (lf 6767240414255134) (lf 14105727527) (lf 14105727527)) (node (lf 8740691487) (lf 8952248134058038) (lf 8740691487) (lf 8740691487)) (node (lf 17622443342040) (lf 11426507803662) (lf 17622443342040) (lf 17622443342040)) (node (lf 208137) (lf 8600953629495346) (lf 208137) (lf 208137)))) (node (node (node (lf 43855495) (lf 215387) (lf 43855495) (lf 43855495)) (node (lf 16241464267940) (lf 8948672842192936) (lf 16241464267940) (lf 16241464267940)) (node (lf 5912387943877871624) (lf 28355622920) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29152811) (lf 11704339026980) (lf 29152811) (lf 29152811))) (node (node (lf 40708755) (lf 14044987168798) (lf 40708755) (lf 40708755)) (node (lf 5516420955310679586) (lf 15416273430572) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 21274189) (lf 15972897443896) (lf 21274189) (lf 21274189)) (node (lf 67490513) (lf 6486178826052646) (lf 67490513) (lf 67490513))) (node (node (lf 18979) (lf 15419385626688) (lf 18979) (lf 18979)) (node (lf 8739121705) (lf 13218583964724) (lf 8739121705) (lf 8739121705)) (node (lf 59093705) (lf 9018899852973064) (lf 59093705) (lf 59093705)) (node (lf 65922747) (lf 6486180168229936) (lf 65922747) (lf 65922747))) (node (node (lf 22726658697) (lf 11978427882526) (lf 22726658697) (lf 22726658697)) (node (lf 8740698673) (lf 24997064762) (lf 8740698673) (lf 8740698673)) (node (lf 124647) (lf 9019862730960910) (lf 124647) (lf 124647)) (node (lf 207143) (lf 8601229312710712) (lf 207143) (lf 207143))))) (node (node (node (node (lf 71301) (lf 219447) (lf 16248963387452) (lf 71301)) (node (lf 8174891678910600) (lf 7190414955148318) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 67207856) (lf 14594331420736) (lf 67207856) (lf 67207856)) (node (lf 26511909) (lf 6274108103346196) (lf 26511909) (lf 26511909))) (node (node (lf 87691) (lf 203117) (lf 87691) (lf 87691)) (node (lf 14910508559) (lf 12529524829224) (lf 14910508559) (lf 14910508559)) (node (lf 8177645701662856) (lf 15348108648484) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248653) (lf 12666411184164) (lf 62248653) (lf 62248653))) (node (node (lf 93847) (lf 23128240172) (lf 93847) (lf 93847)) (node (lf 15717393957) (lf 13767012290604) (lf 15717393957) (lf 15717393957)) (node (lf 108227) (lf 32804497470) (lf 108227) (lf 108227)) (node (lf 16808995443) (lf 8601226896791590) (lf 16808995443) (lf 16808995443))) (node (node (lf 15690632610948) (lf 15421668114516) (lf 15690632610948) (lf 15690632610948)) (node (lf 33737762475) (lf 15421642156084) (lf 33737762475) (lf 33737762475)) (node (lf 128667) (lf 16236078462984) (lf 128667) (lf 128667)) (node (lf 17626477223134) (lf 17615841950768) (lf 17626477223134) (lf 17626477223134)))) (node (node (node (lf 9703941) (lf 215361) (lf 17624163474494) (lf 9703941)) (node (lf 25144678027) (lf 13765133242398) (lf 25144678027) (lf 25144678027)) (node (lf 30788651653) (lf 26876112968) (lf 30788651653) (lf 30788651653)) (node (lf 27577895) (lf 12664263700500) (lf 27577895) (lf 27577895))) (node (node (lf 20733455) (lf 215971) (lf 20733455) (lf 20733455)) (node (lf 16378903745678) (lf 13766476468264) (lf 16378903745678) (lf 16378903745678)) (node (lf 31863445189) (lf 29974100006) (lf 31863445189) (lf 31863445189)) (node (lf 62772943) (lf 16377276038180) (lf 62772943) (lf 62772943))) (node (node (lf 14868142434440) (lf 25007256628) (lf 14868142434440) (lf 14868142434440)) (node (lf 8470687271) (lf 14591904999470) (lf 8470687271) (lf 8470687271)) (node (lf 36375) (lf 9016975707610120) (lf 36375) (lf 36375)) (node (lf 31780407) (lf 9019866489057322) (lf 31780407) (lf 31780407))) (node (node (lf 6415535501558918) (lf 6555859302240286) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 16793233965) (lf 13218598649910) (lf 16793233965) (lf 16793233965)) (node (lf 48719) (lf 8601222870259720) (lf 48719) (lf 48719)) (node (lf 34560918209) (lf 9023578146135088) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 3936775) (lf 216399) (lf 9023585662327912) (lf 3936775)) (node (lf 14645748269) (lf 8952244912832542) (lf 14645748269) (lf 14645748269)) (node (lf 8106588688450694) (lf 8952252160589908) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 6489412817325690920) (lf 5992772710976548) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 21241353) (lf 219519) (lf 21241353) (lf 21241353)) (node (lf 25950510761) (lf 11980288056364) (lf 25950510761) (lf 25950510761)) (node (lf 6020685853485732878) (lf 15349185540144) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 67493609) (lf 9023439096567844) (lf 67493609) (lf 67493609))) (node (node (lf 57750676) (lf 14182433463354) (lf 57750676) (lf 57750676)) (node (lf 33199842983) (lf 7895341500241966) (lf 33199842983) (lf 33199842983)) (node (lf 126615) (lf 7329775102217224) (lf 126615) (lf 126615)) (node (lf 6777925770117427256) (lf 9020691122784298) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 7663276581) (lf 7470927861274654) (lf 7663276581) (lf 7663276581)) (node (lf 8471211551) (lf 7050093540704314) (lf 8471211551) (lf 8471211551)) (node (lf 54885) (lf 11701386236942) (lf 54885) (lf 54885)) (node (lf 210207) (lf 13493731358776) (lf 210207) (lf 210207)))) (node (node (node (lf 19141125) (lf 215393) (lf 19141125) (lf 19141125)) (node (lf 6589011471) (lf 6767379195386920) (lf 6589011471) (lf 6589011471)) (node (lf 28104298121) (lf 15971274248200) (lf 28104298121) (lf 28104298121)) (node (lf 62248619) (lf 8385584908751908) (lf 62248619) (lf 62248619))) (node (node (lf 7400970914441363) (lf 15419376713758) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32664022707) (lf 6556823253969964) (lf 32664022707) (lf 32664022707)) (node (lf 13040392777) (lf 28371355708) (lf 13040392777) (lf 13040392777)) (node (lf 17624191848656) (lf 8316178505166886) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 84643) (lf 17480559688768) (lf 84643) (lf 84643)) (node (lf 10981929802819624) (lf 24460160052) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 47643) (lf 7330462296989704) (lf 47643) (lf 47643)) (node (lf 17346914925) (lf 12668022321200) (lf 17346914925) (lf 17346914925))) (node (node (lf 31319216807) (lf 13765120649246) (lf 31319216807) (lf 31319216807)) (node (lf 17071673) (lf 13769696645184) (lf 17071673) (lf 17071673)) (node (lf 120515) (lf 15962004813838) (lf 120515) (lf 120515)) (node (lf 203051) (lf 31165807676) (lf 203051) (lf 203051))))) (node (node (node (node (lf 71303) (lf 205113) (lf 16386939738172) (lf 71303)) (node (lf 87595) (lf 12803061609502) (lf 87595) (lf 87595)) (node (lf 101059) (lf 8952249476235328) (lf 101059) (lf 101059)) (node (lf 61196965) (lf 8596276678510612) (lf 61196965) (lf 61196965))) (node (node (lf 53288587) (lf 201071) (lf 53288587) (lf 53288587)) (node (lf 23802500751) (lf 8949634914874408) (lf 23802500751) (lf 23802500751)) (node (lf 61709003) (lf 29973576740) (lf 61709003) (lf 61709003)) (node (lf 62233261) (lf 8386546981433380) (lf 62233261) (lf 62233261))) (node (node (lf 48053911) (lf 23396640814) (lf 48053911) (lf 48053911)) (node (lf 15719494197) (lf 14041891248172) (lf 15719494197) (lf 15719494197)) (node (lf 15725791765) (lf 16798746208360) (lf 15725791765) (lf 15725791765)) (node (lf 16808995381) (lf 12117460672554) (lf 16808995381) (lf 16808995381))) (node (node (lf 5298136284355380230) (lf 30107562080) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 33603540122) (lf 30097326132) (lf 33603540122) (lf 33603540122)) (node (lf 25475661) (lf 14311925775368) (lf 25475661) (lf 25475661)) (node (lf 17347443321) (lf 8598479459878960) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 18106885) (lf 200005) (lf 9021519246172228) (lf 18106885)) (node (lf 8245123388097674) (lf 7895339352758302) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 7473132551373956) (lf 15420574711884) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64869095) (lf 14313536387092) (lf 64869095) (lf 64869095))) (node (node (lf 23529856647) (lf 201607) (lf 23529856647) (lf 23529856647)) (node (lf 8737021485) (lf 14041353328680) (lf 8737021485) (lf 8737021485)) (node (lf 54893253) (lf 14524550246442) (lf 54893253) (lf 54893253)) (node (lf 62770863) (lf 8176265381054500) (lf 62770863) (lf 62770863))) (node (node (lf 15482395) (lf 28505319476) (lf 15482395) (lf 15482395)) (node (lf 8470154775) (lf 7893829671742510) (lf 8470154775) (lf 8470154775)) (node (lf 114393) (lf 6203737748031496) (lf 114393) (lf 114393)) (node (lf 64874167) (lf 15965762910250) (lf 64874167) (lf 64874167))) (node (node (lf 8104935922943110) (lf 7892865451577374) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 11126790997698604) (lf 7895342573983798) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 114383) (lf 5992632319232014) (lf 114383) (lf 114383)) (node (lf 201607) (lf 8386548860481586) (lf 201607) (lf 201607)))) (node (node (node (lf 10231303) (lf 214357) (lf 10231303) (lf 10231303)) (node (lf 31856089771) (lf 11842312230952) (lf 31856089771) (lf 31856089771)) (node (lf 14114132549) (lf 17484844955744) (lf 14114132549) (lf 14114132549)) (node (lf 61197993) (lf 8174203796737060) (lf 61197993) (lf 61197993))) (node (node (lf 25097) (lf 13423693290526) (lf 25097) (lf 25097)) (node (lf 50684589) (lf 7893279647489068) (lf 50684589) (lf 50684589)) (node (lf 8389164252632262) (lf 15352406777904) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 67493553) (lf 11704606938150) (lf 67493553) (lf 67493553))) (node (node (lf 29838095510) (lf 25007290426) (lf 29838095510) (lf 29838095510)) (node (lf 16929735396502) (lf 14591915501614) (lf 16929735396502) (lf 16929735396502)) (node (lf 23374409) (lf 9018624975064072) (lf 23374409) (lf 23374409)) (node (lf 33356411) (lf 8319477576945706) (lf 33356411) (lf 33356411))) (node (node (lf 14107824677) (lf 8948671500015646) (lf 14107824677) (lf 14107824677)) (node (lf 17062196767) (lf 13219136569402) (lf 17062196767) (lf 17062196767)) (node (lf 58987) (lf 12113703100430) (lf 58987) (lf 58987)) (node (lf 202021) (lf 16379960391736) (lf 202021) (lf 202021)))) (node (node (node (lf 52761223) (lf 197987) (lf 52761223) (lf 52761223)) (node (lf 14911036967) (lf 7893279110618152) (lf 14911036967) (lf 14911036967)) (node (lf 28104297097) (lf 17622152314888) (lf 28104297097) (lf 28104297097)) (node (lf 65918635) (lf 12116655366180) (lf 65918635) (lf 65918635))) (node (node (lf 9716666117399556) (lf 17480961031198) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 16655125669538) (lf 7049679344792620) (lf 16655125669538) (lf 16655125669538)) (node (lf 28105874121) (lf 31193878588) (lf 28105874121) (lf 28105874121)) (node (lf 17624190787760) (lf 14315952306214) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 84517) (lf 15420057501768) (lf 84517) (lf 84517)) (node (lf 50688695) (lf 13769684058164) (lf 50688695) (lf 50688695)) (node (lf 114397) (lf 9019312169836552) (lf 114397) (lf 114397)) (node (lf 6849983639570143324) (lf 23638603824) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 24876765861) (lf 15414394382366) (lf 24876765861) (lf 24876765861)) (node (lf 17070649) (lf 7473131447949376) (lf 17070649) (lf 17070649)) (node (lf 100003) (lf 17611278546958) (lf 100003) (lf 100003)) (node (lf 198961) (lf 34393324604) (lf 198961) (lf 198961)))))) (node (node (node (node (node (lf 9733) (lf 202035) (lf 16793889441852) (lf 9733)) (node (lf 31317117577) (lf 6767927609027614) (lf 31317117577) (lf 31317117577)) (node (lf 17331155505) (lf 7473268886903872) (lf 17331155505) (lf 17331155505)) (node (lf 27576901) (lf 8599299530203150) (lf 27576901) (lf 27576901))) (node (node (lf 13766479907972) (lf 201065) (lf 13766479907972) (lf 13766479907972)) (node (lf 6319525391) (lf 14591099693096) (lf 6319525391) (lf 6319525391)) (node (lf 31327621769) (lf 14527764144142) (lf 31327621769) (lf 31327621769)) (node (lf 14657821229) (lf 8315628480913444) (lf 14657821229) (lf 14657821229))) (node (node (lf 109205) (lf 15415754145832) (lf 109205) (lf 109205)) (node (lf 7664330277) (lf 7190829151060012) (lf 7664330277) (lf 7664330277)) (node (lf 59089615) (lf 32002333756) (lf 59089615) (lf 59089615)) (node (lf 64875251) (lf 17614499772454) (lf 64875251) (lf 64875251))) (node (node (lf 5263725831013024772) (lf 27431598156) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8471737907) (lf 25802342452) (lf 8471737907) (lf 8471737907)) (node (lf 128735) (lf 7331012052807688) (lf 128735) (lf 128735)) (node (lf 130687) (lf 16378886649904) (lf 130687) (lf 130687)))) (node (node (node (lf 83595) (lf 199997) (lf 17624968783932) (lf 83595)) (node (lf 5372024290913567754) (lf 7472302250819614) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5840188786643076100) (lf 14045648296008) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342693) (lf 12114507882516) (lf 64342693) (lf 64342693))) (node (node (lf 88709) (lf 218023) (lf 88709) (lf 88709)) (node (lf 23533014671) (lf 7894516061208616) (lf 23533014671) (lf 23533014671)) (node (lf 14649955909) (lf 16247770109988) (lf 14649955909) (lf 14649955909)) (node (lf 17074789935) (lf 14315683870756) (lf 17074789935) (lf 17074789935))) (node (node (lf 48573065) (lf 14594747181102) (lf 48573065) (lf 48573065)) (node (lf 15719492133) (lf 15416280793132) (lf 15719492133) (lf 15719492133)) (node (lf 8600134121530564) (lf 17623919951980) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64349412) (lf 8315629286219818) (lf 64349412) (lf 64349412))) (node (node (lf 24607806119) (lf 17484863044704) (lf 24607806119) (lf 24607806119)) (node (lf 16794286651) (lf 6768205708162102) (lf 16794286651) (lf 16794286651)) (node (lf 59095765) (lf 8317823746088968) (lf 59095765) (lf 59095765)) (node (lf 17347428929) (lf 9021516561817648) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 76421) (lf 213321) (lf 9023993147353156) (lf 76421)) (node (lf 8200149547) (lf 14177451154462) (lf 8200149547) (lf 8200149547)) (node (lf 20746823) (lf 15420843147342) (lf 20746823) (lf 20746823)) (node (lf 64868007) (lf 17612083853332) (lf 64868007) (lf 64868007))) (node (node (lf 14177456166022) (lf 219517) (lf 14177456166022) (lf 14177456166022)) (node (lf 12868137) (lf 7895890450753576) (lf 12868137) (lf 12868137)) (node (lf 62233285) (lf 14527771484202) (lf 62233285) (lf 62233285)) (node (lf 34288291503) (lf 9021514951204900) (lf 34288291503) (lf 34288291503))) (node (node (lf 41760403) (lf 51181620) (lf 41760403) (lf 41760403)) (node (lf 5588619561984085014) (lf 7261198164197422) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126675) (lf 8174062599686152) (lf 126675) (lf 126675)) (node (lf 16271600233) (lf 14316489178154) (lf 16271600233) (lf 16271600233))) (node (node (lf 14103629349) (lf 11840970053662) (lf 14103629349) (lf 14103629349)) (node (lf 8740695599) (lf 14592989243446) (lf 8740695599) (lf 8740695599)) (node (lf 6345578553394901072) (lf 8314800894396430) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 220075) (lf 16791473518642) (lf 220075) (lf 220075)))) (node (node (node (lf 39657095) (lf 214359) (lf 39657095) (lf 39657095)) (node (lf 31856089765) (lf 7893141671663656) (lf 31856089765) (lf 31856089765)) (node (lf 5912387943877872708) (lf 14522662278152) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 120427) (lf 6204153822991396) (lf 120427) (lf 120427))) (node (node (lf 6040083) (lf 13216058474526) (lf 6040083) (lf 6040083)) (node (lf 15449483827) (lf 12804923353132) (lf 15449483827) (lf 15449483827)) (node (lf 107089) (lf 17620552187952) (lf 107089) (lf 107089)) (node (lf 67492561) (lf 8174891259944998) (lf 67492561) (lf 67492561))) (node (node (lf 49695) (lf 14182435036224) (lf 49695) (lf 49695)) (node (lf 16255315509) (lf 17478134067246) (lf 16255315509) (lf 16255315509)) (node (lf 59093717) (lf 7330049980126216) (lf 59093717) (lf 59093717)) (node (lf 66975475) (lf 8601364872617002) (lf 66975475) (lf 66975475))) (node (node (lf 14107824649) (lf 7189590321421342) (lf 14107824649) (lf 14107824649)) (node (lf 5730834862954798110) (lf 15418158792762) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 117443) (lf 12663458394126) (lf 117443) (lf 117443)) (node (lf 200999) (lf 8317830188539960) (lf 200999) (lf 200999))))) (node (node (node (node (lf 34311) (lf 213303) (lf 16383181627452) (lf 34311)) (node (lf 31321313929) (lf 12528183700510) (lf 31321313929) (lf 31321313929)) (node (lf 50688176) (lf 8951012525644864) (lf 50688176) (lf 50688176)) (node (lf 28625445) (lf 9023436143777806) (lf 28625445) (lf 28625445))) (node (node (lf 19682827) (lf 209257) (lf 19682827) (lf 19682827)) (node (lf 14910510607) (lf 6767928951204904) (lf 14910510607) (lf 14910510607)) (node (lf 8177095005538440) (lf 14522669618212) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12814616116631596) (lf 12254094320676) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 77459) (lf 14594746656812) (lf 77459) (lf 77459)) (node (lf 8201201173) (lf 13217257521196) (lf 8201201173) (lf 8201201173)) (node (lf 15421268400328) (lf 34415116348) (lf 15421268400328) (lf 15421268400328)) (node (lf 65922739) (lf 8389845784776742) (lf 65922739) (lf 65922739))) (node (node (lf 11842341913732) (lf 27700031566) (lf 11842341913732) (lf 11842341913732)) (node (lf 5660817894048293914) (lf 27411912756) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108187) (lf 13487288907784) (lf 108187) (lf 108187)) (node (lf 6886012573489609790) (lf 14317294484528) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 6836920372497540) (lf 209815) (lf 16799258171454) (lf 6836920372497540)) (node (lf 31587130027) (lf 8950045889560606) (lf 31587130027) (lf 31587130027)) (node (lf 30789702341) (lf 15420037840968) (lf 30789702341) (lf 30789702341)) (node (lf 29151847) (lf 12251946837012) (lf 29151847) (lf 29151847))) (node (node (lf 20717063) (lf 211321) (lf 20717063) (lf 20717063)) (node (lf 12118160657550) (lf 7191378370007080) (lf 12118160657550) (lf 12118160657550)) (node (lf 11688645606021706) (lf 14522670142502) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 12886153764576302) (lf 16789594470436) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 24735459464) (lf 26218133550) (lf 24735459464) (lf 24735459464)) (node (lf 93751) (lf 17477865633836) (lf 93751) (lf 93751)) (node (lf 61017) (lf 9776435043336) (lf 61017) (lf 61017)) (node (lf 64342228) (lf 8315766725174314) (lf 64342228) (lf 64342228))) (node (node (lf 31052357287) (lf 6133646834028574) (lf 31052357287) (lf 31052357287)) (node (lf 8740170285) (lf 7261199237939254) (lf 8740170285) (lf 8740170285)) (node (lf 113365) (lf 8319473013542920) (lf 113365) (lf 113365)) (node (lf 17345856065) (lf 8601228238968880) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 51718789) (lf 216397) (lf 9023994757965904) (lf 51718789)) (node (lf 14645746219) (lf 14589768017950) (lf 14645746219) (lf 14645746219)) (node (lf 60661447) (lf 17482429036622) (lf 60661447) (lf 60661447)) (node (lf 16267907625) (lf 9021512803721236) (lf 16267907625) (lf 16267907625))) (node (node (lf 7259959083209862) (lf 213375) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 23802501801) (lf 22581145640) (lf 23802501801) (lf 23802501801)) (node (lf 14919441935) (lf 16383600024618) (lf 14919441935) (lf 14919441935)) (node (lf 67493613) (lf 9023164218658852) (lf 67493613) (lf 67493613))) (node (node (lf 49100427) (lf 15419383005238) (lf 49100427) (lf 49100427)) (node (lf 24878337687) (lf 13217525956654) (lf 24878337687) (lf 24878337687)) (node (lf 114327) (lf 9018487536109576) (lf 114327) (lf 114327)) (node (lf 17345860153) (lf 7331841249937450) (lf 17345860153) (lf 17345860153))) (node (node (lf 7661178377) (lf 7048715393062942) (lf 7661178377) (lf 7661178377)) (node (lf 17062723119) (lf 24460193846) (lf 17062723119) (lf 17062723119)) (node (lf 17622443342032) (lf 11426508327950) (lf 17622443342032) (lf 17622443342032)) (node (lf 199957) (lf 9023166097707058) (lf 199957) (lf 199957)))) (node (node (node (lf 52252295) (lf 207763) (lf 52252295) (lf 52252295)) (node (lf 89647) (lf 11979751185448) (lf 89647) (lf 89647)) (node (lf 28104298181) (lf 29966235656) (lf 28104298181) (lf 28104298181)) (node (lf 62773995) (lf 7330053738222628) (lf 62773995) (lf 62773995))) (node (node (lf 47000211) (lf 14182426123294) (lf 47000211) (lf 47000211)) (node (lf 5516420680164066322) (lf 23116933164) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 13040393801) (lf 16795920558136) (lf 13040393801) (lf 13040393801)) (node (lf 67490481) (lf 12254362756134) (lf 67490481) (lf 67490481))) (node (node (lf 20003) (lf 26222850112) (lf 20003) (lf 20003)) (node (lf 16257413685) (lf 14180660309044) (lf 16257413685) (lf 16257413685)) (node (lf 115417) (lf 6486037360566280) (lf 115417) (lf 115417)) (node (lf 65918651) (lf 12255704933424) (lf 65918651) (lf 65918651))) (node (node (lf 31317118629) (lf 12528165349406) (lf 31317118629) (lf 31317118629)) (node (lf 17071677) (lf 7261750335934528) (lf 17071677) (lf 17071677)) (node (lf 118467) (lf 19075201038) (lf 118467) (lf 118467)) (node (lf 208167) (lf 9023991536740408) (lf 208167) (lf 208167))))) (node (node (node (node (lf 75397) (lf 220471) (lf 16386402865212) (lf 75397)) (node (lf 8175441434724488) (lf 7260783699850270) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 34410426544) (lf 8951424842508352) (lf 34410426544) (lf 34410426544)) (node (lf 62247653) (lf 6485214337452052) (lf 62247653) (lf 62247653))) (node (node (lf 104075) (lf 207213) (lf 104075) (lf 104075)) (node (lf 14914706959) (lf 8949360036965416) (lf 14914706959) (lf 14914706959)) (node (lf 104011) (lf 15349182394404) (lf 104011) (lf 104011)) (node (lf 62248621) (lf 7331015810904100) (lf 62248621) (lf 62248621))) (node (node (lf 41758355) (lf 26217607212) (lf 41758355) (lf 41758355)) (node (lf 15717393941) (lf 13767013339180) (lf 15717393941) (lf 15717393941)) (node (lf 124627) (lf 32807643198) (lf 124627) (lf 124627)) (node (lf 16807945813) (lf 9023439365003302) (lf 16807945813) (lf 16807945813))) (node (node (lf 15691169481860) (lf 28505337940) (lf 15691169481860) (lf 15691169481860)) (node (lf 25145463962) (lf 28486707252) (lf 25145463962) (lf 25145463962)) (node (lf 8811378329097370) (lf 16373517940744) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17626476174558) (lf 7331842055243824) (lf 17626476174558) (lf 17626476174558)))) (node (node (node (lf 18092549) (lf 220481) (lf 17624968783934) (lf 18092549)) (node (lf 31590276779) (lf 13765134290974) (lf 31590276779) (lf 31590276779)) (node (lf 30791801541) (lf 17481623730248) (lf 30791801541) (lf 30791801541)) (node (lf 29150759) (lf 8597651068055572) (lf 29150759) (lf 29150759))) (node (node (lf 23529856651) (lf 217465) (lf 23529856651) (lf 23529856651)) (node (lf 16378903743630) (lf 8950596987555880) (lf 16378903743630) (lf 16378903743630)) (node (lf 53843653) (lf 14523476500522) (lf 53843653) (lf 53843653)) (node (lf 62772911) (lf 16789594471460) (lf 62772911) (lf 62772911))) (node (node (lf 29039340680) (lf 26886311988) (lf 29039340680) (lf 29039340680)) (node (lf 7664848407) (lf 15416541866030) (lf 7664848407) (lf 7664848407)) (node (lf 60951) (lf 7328538151626760) (lf 60951) (lf 60951)) (node (lf 33353331) (lf 22833297450) (lf 33353331) (lf 33353331))) (node (node (lf 8104935923207842) (lf 6766965536346142) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 11122667829094444) (lf 13218599698486) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 65119) (lf 9023435338471432) (lf 65119) (lf 65119)) (node (lf 67486401) (lf 9023990462998576) (lf 67486401) (lf 67486401)))) (node (node (node (lf 6033927) (lf 218447) (lf 9023586199198828) (lf 6033927)) (node (lf 14645746213) (lf 21238968350) (lf 14645746213) (lf 14645746213)) (node (lf 102985) (lf 17483234340948) (lf 102985) (lf 102985)) (node (lf 12674634408824872) (lf 6203878945082404) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 25103) (lf 221567) (lf 25103) (lf 25103)) (node (lf 46489257) (lf 6556273498151980) (lf 46489257) (lf 46489257)) (node (lf 28105870991) (lf 28366108720) (lf 28105870991) (lf 28105870991)) (node (lf 62771921) (lf 9023576535522340) (lf 62771921) (lf 62771921))) (node (node (lf 81439) (lf 15418170064954) (lf 81439) (lf 81439)) (node (lf 12668992310422) (lf 7895478939196462) (lf 12668992310422) (lf 12668992310422)) (node (lf 8670640303869078) (lf 8174200038640648) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6777925770114281528) (lf 8177090820087850) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 6587435529) (lf 7893140329486366) (lf 6587435529) (lf 6587435529)) (node (lf 17062196791) (lf 7472306008916026) (lf 17062196791) (lf 17062196791)) (node (lf 58981) (lf 8315213211259918) (lf 58981) (lf 58981)) (node (lf 218399) (lf 14318368225336) (lf 218399) (lf 218399)))) (node (node (node (lf 19157513) (lf 217441) (lf 19157513) (lf 19157513)) (node (lf 14911036971) (lf 7048854174194728) (lf 14911036971) (lf 14911036971)) (node (lf 31325523593) (lf 15972884860936) (lf 31325523593) (lf 31325523593)) (node (lf 65920747) (lf 8596691142857764) (lf 65920747) (lf 65920747))) (node (node (lf 76309) (lf 26213937182) (lf 76309) (lf 76309)) (node (lf 32662972051) (lf 7893829403307052) (lf 32662972051) (lf 32662972051)) (node (lf 21273161) (lf 29981968444) (lf 21273161) (lf 21273161)) (node (lf 17624191848624) (lf 9019865952186406) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 85667) (lf 17480969944128) (lf 85667) (lf 85667)) (node (lf 10985778093516840) (lf 13219120837684) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 63051) (lf 8174887233413128) (lf 63051) (lf 63051)) (node (lf 17346914877) (lf 8316179847344176) (lf 17346914877) (lf 17346914877))) (node (node (lf 24874667657) (lf 14039999604766) (lf 24874667657) (lf 24874667657)) (node (lf 17071665) (lf 13769697693760) (lf 17071665) (lf 17071665)) (node (lf 120483) (lf 16236883769358) (lf 120483) (lf 120483)) (node (lf 204075) (lf 31703727164) (lf 204075) (lf 204075))))) (node (node (node (node (lf 75399) (lf 212283) (lf 16799258171452) (lf 75399)) (node (lf 7931189803) (lf 8949633572697118) (lf 7931189803) (lf 7931189803)) (node (lf 102083) (lf 25802371136) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 9018489146722324) (lf 64346853) (lf 64346853))) (node (node (lf 44906123) (lf 203119) (lf 44906123) (lf 44906123)) (node (lf 32124526251) (lf 7050091124785192) (lf 32124526251) (lf 32124526251)) (node (lf 61710027) (lf 15352403632164) (lf 61710027) (lf 61710027)) (node (lf 16317982808236) (lf 8597653215539236) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 48049799) (lf 12805219316782) (lf 48049799) (lf 48049799)) (node (lf 7664323093) (lf 7895890987624492) (lf 7664323093) (lf 7664323093)) (node (lf 6128983214411523140) (lf 17623383081064) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16271059509) (lf 12117461196842) (lf 16271059509) (lf 16271059509))) (node (node (lf 5299825684777029154) (lf 30115950688) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17205014647962) (lf 17484844941364) (lf 17205014647962) (lf 17205014647962)) (node (lf 32817757) (lf 16785836375048) (lf 32817757) (lf 32817757)) (node (lf 17347443297) (lf 9020691928090672) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 70277) (lf 202053) (lf 8319481066606660) (lf 70277)) (node (lf 8245948021818506) (lf 14040011151390) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8036082504795268) (lf 15420575760460) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61198023) (lf 15962810120212) (lf 61198023) (lf 61198023))) (node (node (lf 27824823943) (lf 211325) (lf 27824823943) (lf 27824823943)) (node (lf 12869165) (lf 14041354377256) (lf 12869165) (lf 12869165)) (node (lf 58041037) (lf 28364535850) (lf 58041037) (lf 58041037)) (node (lf 66969295) (lf 9020690317477924) (lf 66969295) (lf 66969295))) (node (node (lf 81563) (lf 30107549748) (lf 81563) (lf 81563)) (node (lf 15988452903) (lf 6768204634420270) (lf 15988452903) (lf 15988452903)) (node (lf 111303) (lf 6274106492733448) (lf 111303) (lf 111303)) (node (lf 66973415) (lf 16240641865770) (lf 66973415) (lf 66973415))) (node (node (lf 86569) (lf 11566109970462) (lf 86569) (lf 86569)) (node (lf 8740697655) (lf 14043233425462) (lf 8740697655) (lf 8740697655)) (node (lf 130783) (lf 6203738553337870) (lf 130783) (lf 130783)) (node (lf 203659) (lf 8597655094587442) (lf 203659) (lf 203659)))) (node (node (node (lf 18632199) (lf 217429) (lf 18632199) (lf 18632199)) (node (lf 45438629) (lf 6415398032922664) (lf 45438629) (lf 45438629)) (node (lf 10890807817) (lf 34124396664) (lf 10890807817) (lf 10890807817)) (node (lf 61197001) (lf 8314941286140964) (lf 61197001) (lf 61197001))) (node (node (lf 41481) (lf 26213902366) (lf 41481) (lf 41481)) (node (lf 50684585) (lf 11980305882156) (lf 50684585) (lf 50684585)) (node (lf 7825252091006094) (lf 15972895346736) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62759601) (lf 11704607462438) (lf 62759601) (lf 62759601))) (node (node (lf 29838095502) (lf 13769707917376) (lf 29838095502) (lf 29838095502)) (node (lf 16929599868054) (lf 15416548180014) (lf 16929599868054) (lf 16929599868054)) (node (lf 31765077) (lf 6204150064894984) (lf 31765077) (lf 31765077)) (node (lf 32831091) (lf 9023165023965226) (lf 32831091) (lf 32831091))) (node (node (lf 14103628297) (lf 11978409008158) (lf 14103628297) (lf 14103628297)) (node (lf 8470158879) (lf 8950049647657018) (lf 8470158879) (lf 8470158879)) (node (lf 6381115388755739682) (lf 8174888038719502) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 204069) (lf 16792278825016) (lf 204069) (lf 204069)))) (node (node (node (lf 27022135943) (lf 200035) (lf 27022135943) (lf 27022135943)) (node (lf 8468585999) (lf 11979769011240) (lf 8468585999) (lf 8468585999)) (node (lf 31329718981) (lf 15346492262414) (lf 31329718981) (lf 31329718981)) (node (lf 61707947) (lf 12116655890468) (lf 61707947) (lf 61707947))) (node (node (lf 18977863510532) (lf 22591334440) (lf 18977863510532) (lf 18977863510532)) (node (lf 16654588003474) (lf 7894104281216044) (lf 16654588003474) (lf 16654588003474)) (node (lf 30253883085) (lf 31197024316) (lf 30253883085) (lf 30253883085)) (node (lf 17623922352304) (lf 15965226039334) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 7125357093) (lf 17481641819208) (lf 7125357093) (lf 7125357093)) (node (lf 48590505) (lf 14044563013684) (lf 48590505) (lf 48590505)) (node (lf 113363) (lf 12250336224264) (lf 113363) (lf 113363)) (node (lf 6849983639570143292) (lf 13492657616944) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 23800924809) (lf 21237884958) (lf 23800924809) (lf 23800924809)) (node (lf 17331157561) (lf 7895343916161088) (lf 17331157561) (lf 17331157561)) (node (lf 8530729332999330) (lf 15962004814862) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 201009) (lf 14319978842172) (lf 201009) (lf 201009)))))) (node (node (node (node (node (lf 34309) (lf 205107) (lf 17618526308412) (lf 34309)) (node (lf 24876765833) (lf 7190140077239326) (lf 24876765833) (lf 24876765833)) (node (lf 33849905) (lf 7895481355115584) (lf 33849905) (lf 33849905)) (node (lf 27576869) (lf 9021511998414862) (lf 27576869) (lf 27576869))) (node (node (lf 71179) (lf 202089) (lf 71179) (lf 71179)) (node (lf 14910510631) (lf 15415736559656) (lf 14910510631) (lf 14910510631)) (node (lf 31329718921) (lf 16247764342798) (lf 31329718921) (lf 31329718921)) (node (lf 16805829165) (lf 8597103459721252) (lf 16805829165) (lf 16805829165))) (node (node (lf 55913093) (lf 26216560680) (lf 55913093) (lf 55913093)) (node (lf 7664330261) (lf 7261197895761964) (lf 7664330261) (lf 7664330261)) (node (lf 54893257) (lf 32804497468) (lf 54893257) (lf 54893257)) (node (lf 65923827) (lf 16240104995878) (lf 65923827) (lf 65923827))) (node (node (lf 5263726380768838660) (lf 17482178690124) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8471737899) (lf 17480549957684) (lf 8471737899) (lf 8471737899)) (node (lf 114331) (lf 8316174478635016) (lf 114331) (lf 114331)) (node (lf 17347436095) (lf 16791205083184) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 99979) (lf 203069) (lf 16795500060734) (lf 99979)) (node (lf 5372024291182003210) (lf 7894514719031326) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5840189336398889988) (lf 14045649344584) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60132005) (lf 12114508406804) (lf 60132005) (lf 60132005))) (node (node (lf 105093) (lf 212339) (lf 105093) (lf 105093)) (node (lf 32123999911) (lf 13216719601704) (lf 32123999911) (lf 32123999911)) (node (lf 14651005509) (lf 16795915315236) (lf 14651005509) (lf 14651005509)) (node (lf 12886153764588622) (lf 15964957603876) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 56961673) (lf 15416559452206) (lf 56961673) (lf 56961673)) (node (lf 15719492117) (lf 8952246791880748) (lf 15719492117) (lf 15719492117)) (node (lf 7755433910044820) (lf 17624993693812) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64349396) (lf 8597104265027626) (lf 64349396) (lf 64349396))) (node (node (lf 23532490375) (lf 42793080) (lf 23532490375) (lf 23532490375)) (node (lf 8202775085) (lf 7894105623393334) (lf 8202775085) (lf 8202775085)) (node (lf 59095757) (lf 8388192490790920) (lf 59095757) (lf 59095757)) (node (lf 17346916961) (lf 8319478382252080) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 84613) (lf 216393) (lf 8319482677219408) (lf 84613)) (node (lf 14642600491) (lf 8951007962242078) (lf 14642600491) (lf 14642600491)) (node (lf 54366919) (lf 15420844195918) (lf 54366919) (lf 54366919)) (node (lf 60657319) (lf 16787446987796) (lf 60657319) (lf 60657319))) (node (node (lf 14179603649670) (lf 221565) (lf 14179603649670) (lf 14179603649670)) (node (lf 17064493) (lf 15415742873640) (lf 17064493) (lf 17064493)) (node (lf 62241485) (lf 15971283161130) (lf 62241485) (lf 62241485)) (node (lf 34288279215) (lf 8319476771639332) (lf 34288279215) (lf 34288279215))) (node (node (lf 41760395) (lf 12806293058614) (lf 41760395) (lf 41760395)) (node (lf 24878343847) (lf 7472304398303278) (lf 24878343847) (lf 24878343847)) (node (lf 108183) (lf 8314800089090056) (lf 108183) (lf 108183)) (node (lf 17345866345) (lf 16240641866794) (lf 17345866345) (lf 17345866345))) (node (node (lf 7663276583) (lf 6415396690745374) (lf 7663276583) (lf 7663276583)) (node (lf 8740695583) (lf 15417621921846) (lf 8740695583) (lf 8740695583)) (node (lf 9022690991124688) (lf 8596275873204238) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 198921) (lf 17616110385202) (lf 198921) (lf 198921)))) (node (node (node (lf 43851399) (lf 210267) (lf 43851399) (lf 43851399)) (node (lf 62218925) (lf 11842330056744) (lf 62218925) (lf 62218925)) (node (lf 5911824443228325896) (lf 15348101308424) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29153899) (lf 6485628801799204) (lf 29153899) (lf 29153899))) (node (node (lf 13380115) (lf 13426109218846) (lf 13380115) (lf 13380115)) (node (lf 15450533427) (lf 13217241786412) (lf 15450533427) (lf 15450533427)) (node (lf 10892384841) (lf 17622162800688) (lf 10892384841) (lf 10892384841)) (node (lf 67492529) (lf 8597103728156710) (lf 67492529) (lf 67492529))) (node (node (lf 25461279) (lf 14594751899712) (lf 25461279) (lf 25461279)) (node (lf 16257413687) (lf 17478134069294) (lf 16257413687) (lf 16257413687)) (node (lf 56994505) (lf 8174474916549640) (lf 56994505) (lf 56994505)) (node (lf 66975467) (lf 9023577340828714) (lf 66975467) (lf 66975467))) (node (node (lf 23800925861) (lf 7893277768440862) (lf 23800925861) (lf 23800925861)) (node (lf 98881) (lf 15418159841338) (lf 98881) (lf 98881)) (node (lf 117411) (lf 12663458918414) (lf 117411) (lf 117411)) (node (lf 202023) (lf 9021517635559480) (lf 202023) (lf 202023))))) (node (node (node (node (lf 34323) (lf 214327) (lf 16795500060732) (lf 34323)) (node (lf 6486041818646664) (lf 8949358694788126) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 34410426544) (lf 7895893671979072) (lf 34410426544) (lf 34410426544)) (node (lf 30722629) (lf 9023985899595790) (lf 30722629) (lf 30722629))) (node (node (lf 73355) (lf 199021) (lf 73355) (lf 73355)) (node (lf 8468057615) (lf 7260510164118568) (lf 8468057615) (lf 8468057615)) (node (lf 8177644761352328) (lf 15347303339044) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6561611424266754092) (lf 8597240898675748) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 81559) (lf 15416291016748) (lf 81559) (lf 81559)) (node (lf 15719492147) (lf 7191378906877996) (lf 15719492147) (lf 15719492147)) (node (lf 43603) (lf 34393341500) (lf 43603) (lf 43603)) (node (lf 8813030826419378) (lf 8600952018882598) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15691170269858) (lf 27700033614) (lf 15691170269858) (lf 15691170269858)) (node (lf 5660817894048289818) (lf 17482160576564) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128715) (lf 14311925774344) (lf 128715) (lf 128715)) (node (lf 9024756340350174) (lf 16241447173168) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 68101) (lf 211265) (lf 17623895038014) (lf 68101)) (node (lf 25144153739) (lf 7472852006637598) (lf 25144153739) (lf 25144153739)) (node (lf 30791799493) (lf 15420038889544) (lf 30791799493) (lf 30791799493)) (node (lf 31248999) (lf 8597238751192084) (lf 31248999) (lf 31248999))) (node (node (lf 12336655) (lf 213369) (lf 12336655) (lf 12336655)) (node (lf 16378903745702) (lf 7261747114709032) (lf 16378903745702) (lf 16378903745702)) (node (lf 11688645606021700) (lf 15348109172774) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 12886153763527726) (lf 17614231336996) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 29030426760) (lf 17480965225518) (lf 29030426760) (lf 29030426760)) (node (lf 8470687283) (lf 12530312833070) (lf 8470687283) (lf 8470687283)) (node (lf 45591) (lf 7328125834763272) (lf 45591) (lf 45591)) (node (lf 126583) (lf 12667216490538) (lf 126583) (lf 126583))) (node (node (lf 31050256007) (lf 11566092144670) (lf 31050256007) (lf 31050256007)) (node (lf 16794286645) (lf 7472305472045110) (lf 16794286645) (lf 16794286645)) (node (lf 113357) (lf 8389841758244872) (lf 113357) (lf 113357)) (node (lf 67501793) (lf 9023440707180592) (lf 67501793) (lf 67501793)))) (node (node (node (lf 51726981) (lf 210255) (lf 8601235755161704) (lf 51726981)) (node (lf 8200149541) (lf 15414400696350) (lf 8200149541) (lf 8200149541)) (node (lf 54365831) (lf 15421648453716) (lf 54365831) (lf 54365831)) (node (lf 12674634408839208) (lf 8601224480872468) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 7689) (lf 215423) (lf 7689) (lf 7689)) (node (lf 25950510765) (lf 17477328760872) (lf 25950510765) (lf 25950510765)) (node (lf 6020685853485732934) (lf 16795916888106) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62773969) (lf 8390120394250276) (lf 62773969) (lf 62773969))) (node (node (lf 79509) (lf 13219146793018) (lf 79509) (lf 79509)) (node (lf 33200369319) (lf 8950048037044270) (lf 33200369319) (lf 33200369319)) (node (lf 126663) (lf 6203875186985992) (lf 126663) (lf 126663)) (node (lf 6777925770117435480) (lf 8176266186360874) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 14107824679) (lf 7189452882466846) (lf 14107824679) (lf 14107824679)) (node (lf 17062723103) (lf 17479207809078) (lf 17062723103) (lf 17062723103)) (node (lf 17622443339984) (lf 8596413312158734) (lf 17622443339984) (lf 17622443339984)) (node (lf 205077) (lf 9023990731434034) (lf 205077) (lf 205077)))) (node (node (node (lf 6977933276680327) (lf 211297) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 6589011495) (lf 6415535471877160) (lf 6589011495) (lf 6589011495)) (node (lf 31325523653) (lf 14527762571272) (lf 31325523653) (lf 31325523653)) (node (lf 65919723) (lf 8174478674646052) (lf 65919723) (lf 65919723))) (node (node (lf 47001235) (lf 14594742986782) (lf 47001235) (lf 47001235)) (node (lf 5516420955041973266) (lf 23117981740) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 21274185) (lf 55344188) (lf 21274185) (lf 21274185)) (node (lf 61186737) (lf 8597241167111206) (lf 61186737) (lf 61186737))) (node (node (lf 22051) (lf 25812596800) (lf 22051) (lf 22051)) (node (lf 16255314473) (lf 14592978742324) (lf 16255314473) (lf 16255314473)) (node (lf 111305) (lf 12112897269768) (lf 111305) (lf 111305)) (node (lf 17488499299514) (lf 8597242509288496) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 24876765863) (lf 12803044304926) (lf 24876765863) (lf 24876765863)) (node (lf 17331158589) (lf 7472856570040384) (lf 17331158589) (lf 17331158589)) (node (lf 118435) (lf 13488094214158) (lf 118435) (lf 118435)) (node (lf 197931) (lf 26324532284) (lf 197931) (lf 197931))))) (node (node (node (node (lf 83589) (lf 198969) (lf 16798721298492) (lf 83589)) (node (lf 8175442375036040) (lf 7894102402167838) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 34410426544) (lf 15418964099136) (lf 34410426544) (lf 34410426544)) (node (lf 64344805) (lf 11289874155540) (lf 64344805) (lf 64344805))) (node (node (lf 40705675) (lf 209261) (lf 40705675) (lf 40705675)) (node (lf 5444222897855679502) (lf 6768203829113896) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 20748875) (lf 28362962980) (lf 20748875) (lf 20748875)) (node (lf 62245581) (lf 8175440747327524) (lf 62245581) (lf 62245581))) (node (node (lf 48049811) (lf 23128242220) (lf 48049811) (lf 48049811)) (node (lf 8202250789) (lf 8950597524426796) (lf 8202250789) (lf 8202250789)) (node (lf 108179) (lf 16795923703876) (lf 108179) (lf 108179)) (node (lf 15733664309) (lf 9023989120821286) (lf 15733664309) (lf 15733664309))) (node (node (lf 85543) (lf 28505339988) (lf 85543) (lf 85543)) (node (lf 33603544234) (lf 17483234322484) (lf 33603544234) (lf 33603544234)) (node (lf 113245) (lf 16785836374024) (lf 113245) (lf 113245)) (node (lf 17557085609182) (lf 8176266991667248) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 9710085) (lf 222127) (lf 8317831799152708) (lf 9710085)) (node (lf 6556273527833738) (lf 8950595645378590) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 28642216581) (lf 7895482965728332) (lf 28642216581) (lf 28642216581)) (node (lf 31247911) (lf 19880507412) (lf 31247911) (lf 31247911))) (node (node (lf 27824823947) (lf 219513) (lf 27824823947) (lf 27824823947)) (node (lf 16378768215182) (lf 7262021992618024) (lf 16378768215182) (lf 16378768215182)) (node (lf 62233291) (lf 15348110221354) (lf 62233291) (lf 62233291)) (node (lf 66969319) (lf 17614231338020) (lf 66969319) (lf 66969319))) (node (node (lf 29039339656) (lf 27691621428) (lf 29039339656) (lf 29039339656)) (node (lf 15986880039) (lf 23386417198) (lf 15986880039) (lf 15986880039)) (node (lf 6165082517612825622) (lf 5851894024521736) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33353271) (lf 13491852310570) (lf 33353271) (lf 33353271))) (node (node (lf 8104385361822854) (lf 7048440515153950) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 5696917197384345644) (lf 8950049110786102) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 48671) (lf 9023572777425928) (lf 48671) (lf 48671)) (node (lf 34560655552) (lf 12668290232370) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 10228231) (lf 211285) (lf 9023998516062316) (lf 10228231)) (node (lf 23801976485) (lf 17475986583582) (lf 23801976485) (lf 23801976485)) (node (lf 10890808901) (lf 30097338464) (lf 10890808901) (lf 10890808901)) (node (lf 12674634408300584) (lf 11429460593700) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 41487) (lf 11841668929566) (lf 41487) (lf 41487)) (node (lf 50684591) (lf 7189592200469548) (lf 50684591) (lf 50684591)) (node (lf 32132931215) (lf 29976721456) (lf 32132931215) (lf 32132931215)) (node (lf 62771889) (lf 9023988852385828) (lf 62771889) (lf 62771889))) (node (node (lf 16530959) (lf 15419384053818) (lf 16530959) (lf 16530959)) (node (lf 16929735402662) (lf 14179597589550) (lf 16929735402662) (lf 16929735402662)) (node (lf 111193) (lf 8314937528044552) (lf 111193) (lf 111193)) (node (lf 6777925769845846072) (lf 8317828309491754) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 14105727525) (lf 11840987879454) (lf 14105727525) (lf 14105727525)) (node (lf 8471207455) (lf 7894518477127738) (lf 8471207455) (lf 8471207455)) (node (lf 54887) (lf 8596688190067726) (lf 54887) (lf 54887)) (node (lf 198949) (lf 15967641958456) (lf 198949) (lf 198949)))) (node (node (node (lf 9293627404848132) (lf 218465) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8468586023) (lf 7189591663598632) (lf 8468586023) (lf 8468586023)) (node (lf 29180138181) (lf 16246152157192) (lf 29180138181) (lf 29180138181)) (node (lf 62772939) (lf 9018903611069476) (lf 62772939) (lf 62772939))) (node (node (lf 18973560415236) (lf 21918971934) (lf 18973560415236) (lf 18973560415236)) (node (lf 32664020627) (lf 8949360573836332) (lf 32664020627) (lf 32664020627)) (node (lf 25469517) (lf 28374507580) (lf 25469517) (lf 25469517)) (node (lf 16386971771056) (lf 22296426534) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 87715) (lf 14045667956808) (lf 87715) (lf 87715)) (node (lf 10985779033827368) (lf 15418152481844) (lf 10985779033827368) (lf 10985779033827368)) (node (lf 63003) (lf 8315624722817032) (lf 63003) (lf 63003)) (node (lf 17346910781) (lf 8597654826151984) (lf 17346910781) (lf 17346910781))) (node (node (lf 31321313959) (lf 14177439082526) (lf 31321313959) (lf 31321313959)) (node (lf 17331158577) (lf 8950600208781376) (lf 17331158577) (lf 17331158577)) (node (lf 124611) (lf 16374323247118) (lf 124611) (lf 124611)) (node (lf 208171) (lf 31972686908) (lf 208171) (lf 208171))))) (node (node (node (node (lf 83591) (lf 215355) (lf 17623895038012) (lf 83591)) (node (lf 5370334616419582986) (lf 7050089782607902) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 104131) (lf 17480549986368) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 6203876797598740) (lf 62245573) (lf 62245573))) (node (node (lf 53302923) (lf 204143) (lf 53302923) (lf 53302923)) (node (lf 23802498703) (lf 7190828614189096) (lf 23802498703) (lf 23802498703)) (node (lf 54367883) (lf 15971281588260) (lf 54367883) (lf 54367883)) (node (lf 122479) (lf 9019865683750948) (lf 122479) (lf 122479))) (node (node (lf 39660169) (lf 13770113454126) (lf 39660169) (lf 39660169)) (node (lf 15718443557) (lf 14591646017580) (lf 15718443557) (lf 15718443557)) (node (lf 6128983214411523092) (lf 16799283079276) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16807930421) (lf 6908254392180778) (lf 16807930421) (lf 16807930421))) (node (node (lf 5299825134215644166) (lf 30107564128) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17205014647962) (lf 32567348) (lf 17205014647962) (lf 17205014647962)) (node (lf 24422989) (lf 7331836686534664) (lf 24422989) (lf 24422989)) (node (lf 17347443265) (lf 8177091625394224) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 39129733) (lf 206149) (lf 8601230923323460) (lf 39129733)) (node (lf 8245948290253962) (lf 14040012199966) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8036632260609156) (lf 8952251086848076) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61197991) (lf 16237689075732) (lf 61197991) (lf 61197991))) (node (node (lf 27829018247) (lf 212349) (lf 27829018247) (lf 27829018247)) (node (lf 8737021481) (lf 8950871865464872) (lf 8737021481) (lf 8737021481)) (node (lf 62235341) (lf 29975148586) (lf 62235341) (lf 62235341)) (node (lf 66969263) (lf 8177090014781476) (lf 66969263) (lf 66969263))) (node (node (lf 79507) (lf 30115938356) (lf 79507) (lf 79507)) (node (lf 5586648824694721558) (lf 7894104549651502) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126681) (lf 11288263542792) (lf 126681) (lf 126681)) (node (lf 66973367) (lf 16378081343530) (lf 66973367) (lf 66973367))) (node (node (lf 6587436581) (lf 11566111019038) (lf 6587436581) (lf 6587436581)) (node (lf 8740697647) (lf 7895480012938294) (lf 8740697647) (lf 8740697647)) (node (lf 114335) (lf 11289068849166) (lf 114335) (lf 114335)) (node (lf 205711) (lf 9019867562799154) (lf 205711) (lf 205711)))) (node (node (node (lf 37556871) (lf 218453) (lf 37556871) (lf 37556871)) (node (lf 31855040165) (lf 6556135522326568) (lf 31855040165) (lf 31855040165)) (node (lf 14112033289) (lf 14521856968712) (lf 14112033289) (lf 14112033289)) (node (lf 61196969) (lf 8385310030842916) (lf 61196969) (lf 61196969))) (node (node (lf 21258761) (lf 12528863702046) (lf 21258761) (lf 21258761)) (node (lf 13217941772456) (lf 11980306930732) (lf 13217941772456) (lf 13217941772456)) (node (lf 8389164252632206) (lf 16246162642992) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 67492585) (lf 8315216432485414) (lf 67492585) (lf 67492585))) (node (node (lf 29838093454) (lf 13770118172736) (lf 29838093454) (lf 29838093454)) (node (lf 94777) (lf 15416549228590) (lf 94777) (lf 94777)) (node (lf 25473609) (lf 11700580406280) (lf 25473609) (lf 25473609)) (node (lf 32831035) (lf 8390121199556650) (lf 32831035) (lf 32831035))) (node (node (lf 7663276553) (lf 6556271619103774) (lf 7663276553) (lf 7663276553)) (node (lf 17062194735) (lf 7895343110854714) (lf 17062194735) (lf 17062194735)) (node (lf 118501) (lf 8597100506931214) (lf 118501) (lf 118501)) (node (lf 207141) (lf 17616915691576) (lf 207141) (lf 207141)))) (node (node (node (lf 44372613) (lf 202083) (lf 44372613) (lf 44372613)) (node (lf 14914708015) (lf 11979770059816) (lf 14914708015) (lf 14914708015)) (node (lf 31325522569) (lf 14522663851022) (lf 31325522569) (lf 31325522569)) (node (lf 8812479994762410) (lf 6908253586874404) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 76435) (lf 12804414010408) (lf 76435) (lf 76435)) (node (lf 16655124874386) (lf 12804939609132) (lf 16655124874386) (lf 16655124874386)) (node (lf 54894285) (lf 31730751548) (lf 54894285) (lf 54894285)) (node (lf 124531) (lf 16240104994854) (lf 124531) (lf 124531))) (node (node (lf 6050564613) (lf 14183643782220) (lf 6050564613) (lf 6050564613)) (node (lf 50688681) (lf 14594320924724) (lf 50688681) (lf 50688681)) (node (lf 113355) (lf 7330599735944200) (lf 113355) (lf 113355)) (node (lf 6849983639570135100) (lf 14317294483504) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 31319216805) (lf 21238933534) (lf 31319216805) (lf 31319216805)) (node (lf 17070641) (lf 14044574554176) (lf 17070641) (lf 17070641)) (node (lf 117349) (lf 16786641681422) (lf 117349) (lf 117349)) (node (lf 208177) (lf 15969252575292) (lf 208177) (lf 208177)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e9aca6d28c1207c9b1e3bca0e6447a21a3dc8fde87c504b0b9809e3138325178c2e6312808e0c9401b4129afe85ca23212e8019172c33e02d9a5d006e23217884066d183d26a98c66882904a6bf837a6b2a1f687c85ca3f88f763f2833e006a23a6d28c0288b623b134a233023a23188dcdfe39462334129afe0b9832a3129b521879b1d3decf7a3f3622f8898cd23fba2072ee8f8644045e307c9ae60b98482178a2066b245e312084066d183d26a98c66882904a6bf837a0b985e26d3808e0ca8bfe3108c4e3129b4a6cf9b5233388323808bba43e9b363dd86723f28339178c12612083d26a9a20a4129afe0de82e633c84761549a5e6cd80b619c83363f18fca3dc8f7641c910640190fa84384066d183d26a98c664129afe0de8bfe3108c4e3129b4a6cf9b5220c8e023278bba1788e3a342800a214620b4129afe07ca20a84d83d285ce1726c2620b13681f26b982e685c9b0a0f49aa613d84f26d39a5e33c813287ec4ba11d61731819b1d412c1f26b982e687e9a6a025a172830832a3108c4a6d29b52882a22a41284da886847604c9b3613e9a5d88ac4a66c7504b0de85963fe8f764129b1e3bc8771889ccd2110620b07c9ae66c787d66cd617387e9a6a07680960de81f20b9a20a6b2a1728899b0a0f4840687d9aa684d9b46196a1f2319a0b63f88bee3b58f763f2833e028805a0a68735889e1fa69a82e6889a0b6384a175889e1720c585e66c78636888ce4a6d4621f3378ce22ca61f3120a1f1886daca885e2166b96173882a1fa69a81da0b9a19a17c9b52196a1f685c9b09885c4e26cd61f76b284820de81f287d620b87e9a6a07681f26b982e612f9b1e6d2a20a86685f26d486363bc9b0a1bc9b361f597b5882c4be6c7831612081da025837a07c9ae60b987261c8845211784626cd87d68828bee384805a6d480a218d9b0a0f484066a99b4613b8c660cfa213165a20f3f191723fd620b07c9ae66c79b361f59b4a0b9a0b62909b5218d8ef26c283d21bc9aa613b9699290c2e682d81da02598de638a20a0d8883e2ca8a4239543632fe805a0d88bfa0168e8208e86b5882c2e61bea0b587ee1fa85ee17a8716207123a2036d2a1bb023a1b987fc2e63128e120ca802a17e61fb0c59b1e193a1b187dc3d21019aa684d9b46319833a3f28f763f8a1f3110a1db33484d26d261b36d4a1973848e4907cc2e6131a1966c2a1b269a81f2190a1d987bd1763f841f307ca1eb0f3a1e186bc3ce0b9853287983222ef8bc286b61e700880260db8bd211d61e3131a1df0b9831b0238319876db52312a10d875c1ce1746167141a1666b261d30a18731859c4da148851e85961cf312a1c5872c2e60ca41f307c9b5231284c6871c2e6843c08e0ca41f36a981f2131a1966c28f9b1999b353dfc8360278c4e21e46eb20d809e313887d07cdaa686c9a6a131a1966c281f20de83fe6d18c063a58c663e68a3228d9b3e20d809e313887e22a8ca64448f7e40d86e93e6daa613182e63e69b3e027a10d3e6c1f20ff9b4631984c68659b0a3a58c060de82da86c9a6a01c8c9e441910a3dc8f763f18f9a249801607d46eb1ba9b0907ce1b269a84c68659b0a8639b3e307807228da1c66d18e96319839e07c8fa33f18f724418c9d07cdb0a0e78c660b69a6a2498016327910a3dd8f9a07c4f833e08fa1871c4c6870c2e630d831d86fd1723f761b313182e6025a1b26d2a1bb310832986dcfca45d900586cc096131a1966c282e60ca8c4a6d4a1b26b2a1726d49b1e3bc849a57761b313182e6025a0c20c6812616a847586bc36e00d847586aca821ad61a72b3a1a32d68a51867d15641e619b38485fd865c08e0fda1930b98319863c2e60278c4e0c8618b449a1874558fb5860cc1a01b831185fccfa04f847985ecc4a6d4864e6c761776d4a17318d9b1d85bcf7a43f8bb985ac4f213da1676979b4e04ca16333c8475857cd1a856cfde45c911d855cb4a2b28b913e9c2de02d850a0cf41974658fa5064c19200d8195854ce12394614f6a19b1e1919a69852c2f209f828617f614702b8c660cf614304f8b2984fce1284ecc2e39150674589166419508f452908d84ddaa66b984de6b261330e5837e6a260f72dda0f584bc2da0b582de729612b23e88de2aa612733d8475848ceda3b58bf9847e0de0b0a11b0a38059249cc660d0491b2498a7a246611720d8a463118881844c2e6843cc4e0ca4ceb33b8cea2ca610b09f828201661072b78269840d0e232bd18242c4cab32b8ba232a60ff24b895542ac93e2714f8b3e290a983ecb76223893227d89b983dc88e27060f33b48f2583bc93226460eb3b48e1a17f472f33c847d09bc46e11d828633d8cfa2ca425b09b8a82096472b1cb8b261ca60e73348d15838cc5a3358d55837c22a0a282c1836c5560dd60d70a482b5834c5c61a160cf83382d20b1949d833d4520b2982d832c27a0ad60c7048812a2ca60c32fa8bc282fc0960ca60bb0b785161c3844182dc1da17e60b30b58309) (ReplayFast.packedGroup 6 0x1a382f20eb9b4631f837203580da00e98de63885fa2f18e162aa8ade3314e436b98e428a5a1f2136a29187cc68e0bc801a6a1a28e8a683763219b4e6c79b3612784fe87c629b1a382f200e85f98a3c7061a382f26388bd60dd80d60339a5e8a39aca1c8832a6cd82c213e82ae4ee628f0069a860b584e6121811210f8fe64558fb68a360bb335a0b98a5dae6390868e88aa2930069a866cd9b1e127a1f387c87d685e622b0bc84da88a803601183762f5860188ac4da0bca2920dd803a03386026978be2139a2298a4c4da2f48c8611f9b4e13a9ac9390dae66a98e4213b9b35390dae639091723eba28f6c7a1f30069a860b5849e8809b52384a1f26d28c1a0c1830a85380766cfa28b3118a4639461f30bc8e1287c801a6a182d663798e230ea2420c0830a8538c26303a0b66cf9b461a588360268a4684a887d890cc3a0069a86017807601b9b3e69a8836291a241880c2d6308864a0c14e436a99ae68808e418a1ccce34562033f1801a6a182d6196a2020cd8ba26cd80028a0830a3ec91763fea2698a0c01a89f9a85390dae60bc801a6a18e4217e8e126d4a27e0069a8630882d66cd9b1e1f5864a89ec30685ecfb245d91533fe8595390dae60bc801a6a182d6011802a01581c607881da69a806e85ea27a17d8bc62f88dfe3868e126d48c22194830e3ed8fba45591424498f9e454a2826c7801a6a18652308a2866d28ef23908d1d8a1c01a6a1865201b98de63881f628c8a366cf896622062830069a86120848611e9ac989ec01a6a1a27a89fc49e6c7627b1c1801a6a19a6a01b82d66cd9b1e85387d689d830185ec01a6a181da69a806e3f78fc66a99ae60b58ba62eb833e00480b6697a17a1c19b366c7a14e12787d60c3a2773eda273455a217413876985ec0466b982f2885a17a6d262173328cd2885a22b11f9ac985ec01a6a182d6332a2226b2848685e843d888c4c211e62173348cce6b285526d362030069a860b5865a1a39aa60df833987cc69207785f9876cc321c086921a58252871e12a2aa8c7a331619730ba19586ccace2aa61170069a862ff8c2286c610f31f82ea0069a860b583122ff8c1a3088c266d29b526cf8e1220d95c734a8bf9545db3e2918e59443c0da0dc4f73026a1150cac2ea0069a866c7a14e185864a6bf9b521a381f3384a0b5006c1f26b995160dea22a5719aca0b7801a0f49b0a0ca910e6c787f26cd870e3dca1f1443d5c66b281f28854f9b04781850cad5c66b282e60ca8f9a6c7429b455910d0a5c29a0a580593e6c1f26b9951600683d26c287f25719aca0b7a22a0de9b36138870e1108f733f78f723fd8595006c1f26b99b1e1ff95160dea22a5719aca6a981f284d801a1019b46319a10e3e68f723fd85966b9610f5719aca3349b4a31082e684395c68769ac93ddcdfe888432b334a201006c01a6c295c607ca1366a99aca0b795160de9b36199833a3f28f763f8832a87c870e6c7502f30da1c53e6c2de3f18fde0cf842f0048445006db0a6a98f9a545832a6a981f2571a1366b282de0de801a00483363f28f766c78fe285da1f1006d5162eb9b0a57181f284d9aca0b7a22a0de801a6b984463f78f7240b9b361f886e50cac08e07c95160b9842e30d832989bd1964564fa73f98f7a3e96223380a22186eccd66d3616b15280ce11d8bd20dd55db13f8595571c4ba0b995c630da10d571e16a12ea1ba6c2a22a545801a07c9b4610b834a6cd95c61979afe87f9b523a595d985ac4ba54581f20b9a16a6a983da04984763398cf237b61bb12ea1b987ece126d461bb545840607ca1fa0b9a1ba37b61fb54584066d183d26a98c660b6a22a0de81f26b9a1fa69780b613c833e3f18f723fd9b3689adb1e1f5859587eccf20b98132154a1f985ae22a00681f26b982e685a95a5899db4a3bc877588ac1f26b9a256310a22a6d2626313682da199833a0cd8c6a02d9b4e1549a5d897ccf62ca625b4559125895c482871625306a9a5d893c836890c98a22060bf20c8c1e28d8851260c2e682f496726089662ca55170239515400d17240057131c38769390ce42251a2410c9c2e630d8325545db1e1789b5200682e6412832630d8c426d1891a6d28ef25459712326973d544ce96544624b0b98325891cfde3dc90461da624328c8a362209b3d88fc0d22aa623b20d888188cc0da2aa622f033836d886d1763fe620b6d39a5e87dc1321cb60c331f9b45117cc4a0c7c2e60c7401b87da1ce87d845e0069b526c7a1761939aca69aa0c2117801a1c182e6049847987dc45e00684ba6b2a17b6c7a1771c39b3544bc1da8664f873e1912d290d1723f1445f0b982da0b782e26a99aca6bfa1f60f49b0a85d83166c7863218d9a6a6d481da8668e1211784621c9872229061770b69aa687d83d26c282e685e9a6a025832a312a17587dc2de85c9ac90c6c2e60c6617312ea1dd006c2e6006a1720c6c4820c6617300682e685c8c420c980966c79a6a193861a6d4a1966bf617300685e26d4a1de)) (q (ReplayFast.packedGroup 6 0xe0848211243030c1a2020c08c1a6d4a2426d241f307c9b51843c1da17cc2f217c4e43044850a111400712084b26b280066a981f66c2801a6a18382112c2d61339b4a3069b1e18b83063eb91723f18fde6cd86668a6400707d9b0a0069a866c7862e1339b4a3068cca12c9aca12082d639083120019b361f4870e8918449390db1e1208fae45c8fde3908bd20bc811269780ce14f85b20db4e43332801a6a182d685d8449259c48207d9b0a0069a860b583120c08c0e0e09b468439aa51ddcb4a29447730b5838214883391a4c01a6a185326a99b360e0a26107dc7761bd81f50cac1328b241f76c787761a39aa66cd81f617986961a4865a39082f20069a861dc89666b2832a12084aa6d28126339847614ea1f5845d1723eb830d0cac9666b2801a8539b1e1c19a860b5832a3eb8fb645c91563f1904e8459b52876a166569853a8a861db12da265845c01a6a182d663798e28459b460e28c660ce84b2859432b0069a8669a806e85382d663798e20ca49670069a8669a806e8539b1e0b598de63884928b991723eb832b0c4832a3089b468459b511dcce421dc84ce1dc9b1e07d801a6a198de638a2d26cf89666b2849263898de39081f61dca2d26cf89666b282f21dd868e6a99b368599b1e19687060069a860b5a2e645c8fae8af832a6d1841287662bf0069a860b5800610f8fe22629176414a2bd259cc3e1c88726339896634e62d31dc9b1e1dd868e6a99b361968e420069a860b580768b49aca124a2e23eb91728b9cfc63f7a2998b8c32a8b7cdc66d162db0069a8612482d682e843e6d381121519a5d8b4c77207d98de63887221c9a2b2022a2c51dcc7726d250572eb83451dcdb1e0069a8612a87761a39aa66cd81f61a4865a1c18e420bc82d61dc91563f9905612c9aca141a2251dcc7761a39aa607d85e61a48e420bc8fce6c7801a6a184aa6cd865a1c182d6638905612c9aca8a68fde45c90460a187363b487da1da87721928eee6d49b563dba15639350570069a8612a9b3685990566cd98e22d7a0d61f693960b296160948b91415c08a0069a8612a9b361c182d68af90564508fea8899aca8b1c12605562bf02281560479a5e1f687cb0ab87c9845cc2e84547770069a868af9b4a1dda2af12a9b1d1dde2be6d2801a6a1a2ae8b59b5230881f61c182d66c7a2c63bc87768af9b4a390a2d212c9aca334a2ae8b59b526c78ef28b1801a6a18c2207d87060b580061128fe63f7915645c8fb641183061db837a1f387018b4e2be6d2a2ae8b59b526c7a2c63bc95dd8afc1f68b482868af62d70bc8e1217e62d38aba2cf0bc8e1a17e62bf63798e28aca2bd41fd0da41f62cb14d84758afce42133a2bd8b1c2f20069a86192a1fa17e62c32908fad87ddb4e6cd801a6a198e23718dce16b85aa6d19b5683c838a1f78f0e555432b0069a8630382d60ca47770c48fb6455904e1dd432b0c4830a0caa1f58afe2ae0bc85fa8aecbc62f88d398abc04600a81e28ab9b1e12081f60069a8663798e212484aa6b29b4a1c981568acc96e2638b298abc01a0769a6a07d85ee071a14e8ab9b4a8aca1c66d462b30069a8601b82d6308a2b18adc89224862af076801a8539a6a071801a6a182d68608fba4508f9e01b81ed87dc38a6a961c730e8e49845c41287145eb30b8e4907de2ae0bc801a6a182d68ad865a1a39b366a981f617aa1166d18c0e319838a0c28fae45c8fc60d0833a02d84da14185226979aca87d9b4d845e2b61a5869239082f263798e2104a1166d48e128668c2e076a1c73948b5a2b4a1c6293611707d801a6a1864a6c748833c3984117ac2f20069a8601b9a6a076a19a6c7864a6d441f78ad868e6a99b361a58692196a2ae39082f20069a860b598de63881f617fa19a2f18bee3869b5230885ea0c48306017807601b838a6cf9a6a6d1a12a0a8829e21e896a2ca45eb2f8801a6a182d63eb91723f185ea6d18c660e289260ce80b613685066979aca04c847d17acfae45c913236b8dc63769b4e6d29b5631a8cce14885cb3c38d5107de2b61a39aa66cd86961a4865a8ab8e420069a860b5802a01581c607685ea69a806e2209b521728e5628c81f63e791423eea1160c445cb0069a860b58bc22ff8c2e0c49b463eb8c660e291723f185c9220c01a6a1806e0bc82d630883123eb8fba45c91423f18f9e07d8a3228d9b3e2208bc230c9b46319838a172c5ca0ce85066b248830069a860b598de638888221fa12a6d18c660e2833a054a1658ade2ae0bc801a6a182d617d85f238481c60769b5269a8c2201b86528acc3123ee91423e781ed8abce420bc801a6a1a2a66b284926c762a76c7801a6a184aa8a962ab12484aa6b2a2a76d28126339a2918a8c5366d39a5e31aa29f02d83458a6c5061c3844210f8bae00483458a5cc762fe45cb0bc801a6a182d6172847e01181321809a5e19680b60d045cb0069a860b584da14d85c98a4c4b211e628f225805987cc83228d884d390dae60069a86390837e6a9837a) (ReplayFast.packedGroup 6 0x6a186266cd84da0b58672175900e4508fd23fa8bb669785466d38cd631a83012edc11202d905611346a30019afe0039b52380801a6a186266cd84da0b5853614c853a6979aa66d3867202d8c6a175a1b60d1400f0069a861a8800e3068c0e1dae2de6d246a32eb86a26d3876a3689b491a8c0066bf9b363f384da0069a860b586e66a98bae0019afe6cd86723359aca14d9a5e02d83463f291764018bb61a846e714c854286e9ac9003db360019afe00386e619686721979aa66c283de16b87011b9c6e66d385426a98c6636b9b451b9cbb26cd84da0019afe0069a860b58c6a6a9853214f9aca6978716044844e3f9915640286a324985d5003db3613680066bf801a6a182d61a89b4a1da9b4e00391024168fda3fb86e66b2853614c9a5e6a980b619c83451dadb3613680066bf801a6a182d614e85421519aca6a99a5e1b9867202d8fe63de8345003c6a26d29b3613680066bf801a6a1800e45d8fb23f890061b99aca1da8fcf1c29b1d1dac01a6a1a2ae0019afe6cd85326a986720069a861da89271859b1d1dac2d6174800a0c446e70b58716125a225003db36136913600385ca6d5400f0038dda6d1442f2f58e49003c01a6a182d66c7842e003807601b8bba6cf9a6a37fa2891a8e2423719b4610b9b1d110cfce3c3915644e8d5110bdb360019afe0069a860b5861610b84926b2853614c9a5e6a980b619c838a249a2c20c3442f0019afe0069a861859b361c284da0b583123eb91723f18fde11086a26b29aa614d86728a79a5d107cbe239243030d1801211341f7196870107ccc226d48bfe3099515001db3610784da1b99aa607c904640c83023eb91723f78fc607d9b0a0069a860019ae60e982d6199a2620ce83366b28bae10b441f07d9b0a0069a860019ae60e986e6107876a84d81f241194d91dac76a6cd46e76cd86e640cc0068a09ae51b9c0066b981f21b9865a88a81f66c287e2411801a6a183a641346e707d9b0a0019ae61f881f2411801a6a183a60bc82d61b984da40c9aca4149b4a30684a289e5053339812688850331b980066b981f2411801a6a184860c08fae45c8fde40c855689450336b9801a6a184866d3a0ba6c746e70019ae61da9aca07d9b0a1f8801a6a184860e981f241183023ec917640c86e51dac1f66c280066b987e21da812607c904607d9b0a0069a860019ae60e982f211b8482413e17a0c047738868fb11dac1f20019ae60bc84fe13ea20907cc1f66c2801a6a180066b987066cd87e26c7862e127a27607c46931998c6a1dc443f31fa0c10c0c1f66c2801a6a180066b983a657941f307d9b0a0069a860019ae60e9862e0c0405f04e8b29001c43e07c801a6a198de63882866c784aa1249b4a6b287268ac81f200181f66c282f20069a860b581266c7815618b84aa01780926d29b3e3398c2611d85321a49aa63f1838284541f307d9b0a0069a8641481f11a8c4da14ca2da6b241f310f81f244b87ce1c19b3600181f66c282f20069a8663882866c7876a41391563ed95e60e083b66a99b461a8896669782c20ab938907cd12e10f95f20de87ce1c181f25798fb6455a2166c741f307d9b0a0bc801a07c9a8557cd12e00195f207d9b0a0bc801a6a181f252d55f307d9b0a0bc801a6a183820ed9aa66d18c7e16b8369579c3026c741f318e863e07c9a6944bc01a6a19b3600181f66c287e6573905318b9b1d1f2e14a2ca443f4119b360bc9b1e847912e10f9aca853800607d9b0a0bc801a6a183820ed9aa66d18c7e5c4443f0bca11e07d9b0a1f480060069a860b5870e52f83820ed9aa66d189666978512044843e3f8917641495e619687c9579d4be57986d257f512f57c82f26c7a11e07d9b0a6cd87d241180060de85a60c08fae3ec917245d8fc63f790321b9912e19686666b29aa61c3a0ba56a9b4e1448c86697a0c3033837557cc2f26c7a11e07d9b0a6cd87d2411800657c870e6b2a0c20dea14f0c08fae3ec917245d8fc640c912d830c1f66c287d200182f284795f21c39aca0069a86530a0c20e084726a98bd25c4611f006a2aa6a160c31f4801a6a194c257c83821c39aa614c9ac95c4c53211b80360db512f4119b3600181f66c282f2638869211b847200d8026011804e04c8be233c86026979b4e196822614a86e684795aa1e09385411c1f66c2801a6a1863a18f9a6a6d4876f0bc912d112ccd6146811211140071129aa600180ce14f876e12c9aca12081f66c2801a6a19b1e18b83023ed91564139b361f49711259c53e31f83e688b476f07d9b0a0bc801a6a1837a0eda0c20db400712c9aca69780061449b35001c4b26b2811207d9b0a0069a866c7862e001876d0c0c01a6a182d60c0476f120801a6a182d66cd870e10f8fe64558fb60c18c1a1339b49001c1f66c2801a6a19b1e18b844a6a9800612c9aca12082f20b583b66d18c7e6cd87d21c3843e3f98fde45591723ed9046259876e01d84ce6cf9b4a20d8c323bca1fa2fe444b12c9aca07d9b0a0069a86))) (q (q (ReplayFast.packedGroup 6 0xba843d112c2de112432b0bb8329866c2ea88b45db0bb85d9849c2f286660f30bba12583acb7a83c50ab2dd90a96a1c2f283a472f0bb872d21cc83621c487f20d887d079ca2e07943230b983210dcc2ea0dc43770ba837511bc2ee11b4b9b2dc8b992e4cb722e44b8f2dc8b8d0dbc2ea0db436b0ba83690d9c2ea0d94a4f2888a4d250c83e250487720d887521ec83621e49bb2dd89b92e7cb722e748a720e88a511fc2ee11f44730bb847111ec2ee11e44770bb847526fcb7626f49b72dd89b5270cb7627049c72dd89c53cbcb7a3cb4f1f2de8f1d3c9cb7a3c9401b0069a8517fc2f217f46030bc860117ec2f217e45f70bc85f582dc2f282d42bf2df82bd0adcb7e0ad4f232de8f213cacb7a3ca4e1f39c8e1d414c2ee41449670ba896585fc2ee85f61af12ba1ad837cb7e837629f016900a086825d882c9ea882629b2d48b722b58a162e4628b09e82360b0cb7e0b060cb2dfa0c98a0cb020a9627f2248aa989ec2920aecb7e0ae62738558ea589bcc76331626b2a98261899cb762238aa9898c6421949d25896c3a272b625323a8aa941ee25a41e624742f9189890c332782622b2a88921888c6d23998ea527ecb4e27e8991886d15e3a750674198811427e26e4274eab3aa915a464d1962da91923c562173b18b6a1ea8e6e3c5620b32680ea21188d5073cb7e0734b972dc8b95078cb7a07862030f29a9987ec25a09782261c05713223971187dcaa209750bf43c90bd84acb7284a5ab3034818d6a4db5e6a4838a6ac61db465909d43fc2ee43f61bb1ef86891dacb7a1da61b72df87691a2c3321a260f7281a0f53fcd14a3fc517f3a986af1ab917d418cfea41861a74d58ea5847cb7e08d82920b060d324c8b291abd18245746ab1aa8aa61ab60c33af8e36535c7523bf54d33d88821532c20a0898ad209854c32c08b061cc54bf2878e3228f4fcf2df8fcd440cb062bd9101407d01e52f94ca2dc8ada2e5a0c23da94c14d5ccae457501f40793562d482ca532501f2df901e08da0c9533ce3a3a954c73988fc552eca2286954b71a190571c6901a40ed18240e504f3ad904d407d4be5328b522dc94ba82e935608594d2847a0d25338ada2e58f665358eb61f0904e467916640794b6415516f01e8155415d4be532a0d22dc8b522b68b963d994d682e935652ea11e5348eb6413919246590ae45b94ce0a9905607a94c62878aba2d08a3d858e1621a15017465901552fe0ba0b2935552dc28652d94bd868c21e57c61772d69055859cd86853616389b901552ddb4652d61574229159430d1964308a6d853ce7239e8bf9847cf3284794ca84dcb722d4a12b2b68b95847d4ce3d394d1845ca22868506b41b9069835c1ea0a960d3530a0c382e82c64d560bb2df821e832516f5338e2238c916d6d4d1a2429d14a4295b4f38d8ea56d1ce661b2a0d1411e1224115b3f09e910d6cdca2a2ca50471cc8736179904545bd4c6288916d6c2e0c60165aff2dfa0d56a9ca962a9a0d51ddca221dd5a6b1929d21697c686638d16640758df46590161a1571335e89b557fcb7a3c88b260ad55f32dea0c9579cece3b28bf9387ca2a3b28e1d545c51a7c254db2de8ed23cb4a532888a51292ca2229250ef43c90ed45bc20a29451572de8d7e3ca4d8b3618d8a2fe513f3af874a3bf512f3588d6e2fe510f2df910308d82b542ccb520a9502b41b90292e9c75e2e94fab3ea90b143fcce611d50b7437908b4659191415c20a0a9504f2da8e6e1f08f15411c46a2fe50330d686b9403ce6e1e48fc5402c20607f8059401c88e2484feb460917d3f8d0b63bf91664614fdf42c91824224fd345990b53f3c2368354fc72da8eb63cf8ba63c58fb745f8fab46091992bbcaee3bf4f7743c8fa9380d0ee43c916d2edc2262eace7e1ac4ba73cf89273ad8efd1dac21e83546e72dca1551a8c28e0ad430b01d8309177cace2d68a4d176c126153a16107ccc8e3228aa9078ced2073ce7e3c8401f0ba8c8e443400f2f88bea07885fd002cbea2f480c20db40070069a860039ae689f85da0039ae60069a860019b460eb95e63ec91763fe9b36136a269001c5da0069a860b586a20018bfe30c831201d9b3d001c5da1a8801e0739a6a1b980066bf801a6a182d61da85de00281f20c4476b0018f766bf46e70039ae61769b366c787d6007a27240241cf17686a20079b3613680066bf801a6a182d601b81ce86083126d28ba22e98baa177900e450913e36f8d966d585ca6d346a31769b360039ae66c787d6007a275176c0066bf801a2499a850c0cc3284a8cc5007db360018fce6bf400f6cd84da0019afe0069a860b5800e6d486263088e0200787061c59aca0bb853614c853a6979aa66d380b619c8c6a0d18fc63f2917245d8fae40185da002a2a60c4401f0019afe0039b52380801a6a18c2218984da0b586a26b283026a9854214f86e66d39a5e044844e3f991563ed900a43f85de002801e0c48bba1258c5a1da43031a89aca0019afe0039b52380801a) (ReplayFast.packedGroup 6 0x3c9649b2f185f5925c30e924cca2923d0da3f0648b09e8b5e0a964873b19191920cb1e264647f2a08aa2247647b303a0b28b0833d904cbe239463c7398a41140ac61a1a1428b885902a8f1422b0a2822a0ad64775848849851c28a85164731219ed98afc2761d48ebe8af646f1e982166d182764098f760ac646b7c881b66ce64673cc8825918c27a0a9645f3b49aa63c849a724b89a5916c4521ca628708ca2858afc5c61e990566d14b4f2c18b028af8f21284cb4e28464572b58a162e75b470859b45914c27e0a9644f0a182a5257cb3e211895d6d1c7a66d1644b3d38b3a8ef6447399a3cd910cece3cb643f35f8d7a0634f033438f0190ece6639897a18efce368ef643738d8e325c9643312184a21279e7990bc4921259f0590ac096909cc4a8726423026a23942dd0b62e2641f2cf8a3d31dcc7a31d8aa9906cb3228f64133d0a4110b7c2de12183098f6c4921279e5169ae3da9069a6a7e3641b187862675763db76ba3da81251934648b89905cc42134a1c9904cb328c5640f7da81aa707640b2aea40738e8b3e8c55a4f6928ef26936403891892559cc7c21f196718ffce3689cceb689c8b698fecea63808b898fdce6239997958fcce328c563ef385a0b58face1282d63e71cca0f21ca60ff211a0fd8f8ca0a2e663df13090fd674d956688861667463db1859f9d8f5c4521cd63d31188bf940ad02a46a63cf2aea3cb38c8b428c54a132848b998f1c7aa6d163c32c9a2818efd17e8305a5f39b9a5e46763bb2238a0624863b704186fa089a1058ecc2868d745df218820e17763838e089118ebcf8634663ab35f8f25464d19243763a738c8ea58e8c132016514704c91458e7c182271639b33c854e11d639704984758e4cd828e3c9fe26f638b27b89f2587638717e804600a81558e0c08688e637f20f8b298decf3a595637735fa0e98dccd7a26d636f38f94d58dac4660d580598d9d5e63c763633988ea5535cebe535635f3b487318d5c46a1cd63135798f218abe19e212561b0ea9ef1584d0823f0560f3cca1354e5cc3e21e509b426820a4e5428f0a3816e0b053974e5909a5838b4a2b68a4e2948c462888b728c48862055a34a83148a72298aa9583d396426960b2d28ada1b9897629356072d48b95573c1628ab509b58493962b68b522e4909a2ada35e581509b4e58ada2d48b925738a0a583495f28e909a25755cf4e58ada2d48b92272961a58495ce38fa356582a0fe2118a1658160ff2cfa0fe4268a398d7ca164e5635b3af90cd8d5d3968d4cada8d3cb4e2848b91463ca6e4675043410918d8d2ce0e39263471b28ea58d0c88e26d633f03c8222097633b29f8aa609763373149617024887505dc092311887d05ac16a05d80592d9c0ce2d9539758582ca82e93958cccb5e84282a583bc9fe83b622739ba2258cbcc4e88e632b08782bd8c9cafa0a963232a9826943ad0a643a631f088a29d8c6c88e0624fdf2ef8fdd8c5e1a628f6313293a30f02488798c2ce1a82d63078918ef56d4c99e6d48f118c0c17a0af62ff04781558afcaa60ad4aeb281a2bd256c95a2ba8ef52eac2362ea62fb39f8f2d8bdced23c862f33ad8f118bbca6a3a962eb831815545dcaca45d62e72fea2e324e8d6626d62df346a2db43e91098b4ceb63988f118b2c2920b04fdf2f58e4533ac8d63f78a3926cccea26c89418afc88e26e62af22289a18aac08621d423b24d8b2908bc23a08b62a73ad8ef5840e10228e509b42690b98a4d0166d1616b2cc8e3a85a628708a8059898ce62889ceb62da620b31188794d5d35628e4e5b24c89b5393ce5a2f18e4d879cb522e461d724b89a186ecc0e82c61832cc8f4e38ca16b2e2a10228f614708a81e584ccec62da611330c8879836c34a1ad571324b899d465c07e0218a4d460c0c62aa51772d28b8d08bc22e016426f0bb826d45ccab6882516739ba1b9172cc5a1725163023a111453c64e898514b28197110c2cc260c251470bba169450cc028a151330bba291390c2da39051230e4a1310b8c2e2875511b0e8a14543cc2de889506f0bba1e53c5c2d686043370b683352d9c2ea83645d70b885d5174c2e2174433f0b6833d0d1c2da0d1433b0b68339111c2de111444f0b7844d212c832212484f20c884d214c83221443070b583050c4c2d60c449a32d989a128fca1e28f4a3b2878a392e2cb622e24b6b2da8f150accb6e0ac4f132da8f11267cb6626749a72d989a50c3c2d60c3504341b9041424d0f242450d345d90d141dd17641d4fb345d8fb143ed176448509b452909929bd16629b50f74599161404d1664044e074608e05432d18243250974609095433d196433505b4169145436d05a446508341690813e4d0da3e4503745090353e7d1423e74bbb45c8bb9435d17244c4e074538e052eed0f62ee50d343e8bb92bcd0d62bc50cf4338af1432d0d22bc4a6f4328a6d431d0c629b62a331983430b6834188bc21e0ad4f1b2da8f191a8cb7e1a845df28885dd82fc07282f443f)) (q (ReplayFast.packedGroup 6 0x95f46830ed9ad9190c6421a0642f121a42d984cf46984597f2cc997d7e6ccf27e65f970209f95452cb7a452430b0b583093becaca3be66133b187862dace622da64bb27089be227a4b9983cf6220761b3288a1b1869ce3226ce1a628e41372888b5a2ca813626c517f398917e2495cb720d8bee2f28b5a72d660b9828f563d392d9982d2e23d693514cbdeae7d0848a805528b4a2932e18d864a74c532f7eca03a18f9d514a2dfd6768862e80e52774cb927638c92894cbce3a38d932d3f8ce3e3f85e1b2ac8b4238c8f4e3f8cfe228f522b3d39229772cbee2f28e5572fd19a3fa8ef56a7cb5a6a749fb20d883e27e4a4b2b28b4a2925aab20d8bee2f28aca2d29cb56a4daaa6a483a20ee9cbd764c8362fb8bca2b49cb73928a493c1ce323c15b5f0fe83216aadb5e7868386764512369b9dca4489cb60ea9aa9075c9ea07565e794884d591ce47274665cb2de8a2620ea18339fa1814bbd2ee27489e64bc52ef4bf89da4bb5a9f2b49a9d94cc27a2ca637320f883a8dc5dcb69b9aea741838677263070ffa1c1860c2262aa533308d86b54c3e46e49f52fb4c392fa211933144cc12644c597f2ac8b893c1cb428c18a3d3becb4a2934ae33be8ae23c155b3058815e56c596f2b0a181649c13233ca531647d92665b997e127991d65bc48a979592766b9926124996d893cc2e33159e300899c300d8155652e5ca652849e12a99c1652d926129994966dc09230fa24d66cd956688849e673593764d99e212799b164ed9b664e660735d8d6a2fe6603352981197fcb762df815e97ec166522659796595a197dda4a68884aa65563df049a3dd97cc2f20bb8739665d99665f8496680599712484aa665511b0b6911966ed8da64c838665958cf63399b997bcbd211d59b766d849e67c65eb9238c9d979c48664c65cb68099ae128993196fc12611b658731f8369669cc361029943020832164ac3f297258eb2c38b0a8f558d31168456977a5860dc58cf63398ea0ea9941633c3ae96f58c363498c264983b263358c30ef83a663058d3669992a0ea98d1978c90a04265df2f6835e01659bb64998ce0ee99b9976cc7e0dc65d703080be15865d3512884650f657795d9459973c7b65d265cb31fa5c70308371970ccd211165bf0f198c196ed8320b29455856e15a11265b73218369657c0ce0d959171f197b9631d8c665798ce0e19925631d8c60df839263058c763183aa645568b058968996cccce34665af266a0e196acf365ae65a764c99ae0df9965968c07e042659f030836d693c0c20d95a4331f836d684da426849a223b99a01690da4e3bb8eea69065979658f3a966cf3656365975668f42564552b96593821ee9529965c7c61ef9361964d58e3ce959d963e2c2953658b1e787921e19405961c0422fe65831ed955595fc7c21ea942195ec0ae95265771e997b995ccc860db656f199833995ac0ae0d065673d68f5262d65632308ca1957cb762df811e7a4655b3358445614c9ee27589ea61465573038c5a9248305954cc5a328654f02d852695250c73338eee3454e0738190c5538d4e254087b64d6654b31a833d951c11e062654304c872d818d54a55089d254f5f630cf9ecb32890da3f65e9302f8189675cc8686644ff13f99d666983ae64a468318c863a75644ff13f99ba0ed992513fc3a60f09941138c4e27c89e4e1459f61138c4e281884ea7a444e313884fe7b2467f1a08a6a19f5adb0eb83ba6b6653f04c854a11d653b019a0b112dcce612d832994de18a3466533154847594bcba22eb8d19715e52e7158646745652f186861670a652b2a98f21226cd7222689b5898cf36898495f23f8c32021887d075cab6257412f075812e01665272af8b3a2e24a57033a4d5267d1a246990a643b899e2958b89948c12611f651f0218c3223f88797e6c53a11d5a9f0828a4d69bda9e0eb83960f19a6d6a7df9a0ee838a6a75f9b7e69a75946e51a79d9d4e1219f01946e51a122849e737651b7418492791651733ca395944cd7a2868df9943c1da180650b3688825941deba1249d99940c38a0e59cf573ede3a73e84927bd64ff93fa50275884a6750650312784a27fa64ff73e9f1e12a9ef57e7c7a61e893b97e6c3a272a5f970fea1917dfd7325f285c65e35f737dc9f7e7e78e967e65f7393f9f963a49f7193fce9a3a39f7993ecc420c74b673218b6593dcb4a2b28b955cfd73e3ce974193ae4ea93ccf2693bcf2a39e95e593acd6235ba313853a3118eeccc28ee6133398a131939cbca2fb8e4905ec17a05b8059938ca1a937cdfa26b8de9936c2ea0b98425935c37639e8c863cb64d32b3a3b9933ccb635d8df5499c2f20bb872a49948d721088d5932c5f63868e163c864c73928c4629364c32c08b061cd64bf3308921855cea68558f1192ec93e01664b72b3892192ccf6220964af022809229364ab1d597358c2c7368c28729929e41630a8425846c22a0af82ba08ca119928e14e3ca6417023a415927c11e06361673c8a166) (ReplayFast.packedGroup 6 0x20586f61bf86be0aa8f62433974e7c8977e050a46a07081aa8139bfe02f9fc39918a06062577f877977d2dbcade042494b2db82763af89495f1c61a8584f071319f951c7e32e3938f061c74fb702f81853c1cf6290d894620685ba16d8dce3ed81ea081a1925f1973a5c995d63ad8f055f1e6da4a28e62343963a40786de9024fb7206825a9cda7391c7cf628cb8e4e20685b63eda6ea90d8b463d88fb69b0871e7f081ea081a1929c78eb69c597c62ae8fe17f0c2262d1a26a09682621ad8aae2b780c204280829c8471f0898fb690d8b467f0a3b607a81fe615a7860d2a7029c2a6b61c767871ad86aa39d85fd7f0c22689a825a1ad83d60d2a7027f09c8e18e9d699b0e436433974e1b29fc18cbc9469b0409f027a32d9e0c1ea913487321d88723df808630c84312bccd9e3c74a6f29b8af19dfc1da17f677b2278aa99ddc3660da80d607c677380e9f5a1279da13becaca1dda20a3be676f23d919621e676b311a30d9d9c13e11f67631279da5814e0520ab9c119d7cce611e66c71f187c259d574f5d387b61e997955d3d7d21f0974d3d9cf669b18b95844c8f2844498331389819d6c5a620654bf2ae94bd9d5c2869d4ced21cd674f0a78b299d2cc4a12ea34a1ce674701d8c26213907e3ef830a1d9830d3c1cd0e3c167433838edd107cbc21075cbf3ad9cbd9cfce6208c673b930a44d9cdc07a9ccc4b28b1672f311a72b024a2399c9ce7e3ca5cbf72fa26129dca762ca67072dea17e0498b2a3b38479836cb6e83658572ae8ac6615577f393a4363eda2be9b697c61f08aba9bf57738af9531433e4362d18b6e5d396e29c1978609d8ebe8308a1e2ae917a46290ce42f977e28e88465dc67239c7917e9c586de54c671f59395960be86de74e4f1b24b89d2352899e3c6671b22589219a5cace8ee61cb310a1c98dacf628dd50139a58ea5195c7662b882fa4619012195520f0bb94fe483a3699c5cb469ad4ae334387662b867132efa2499c3cc4a892670b5f497c68988faa52f67075d396e29ad97959c0e7021ed87c659f67035f487ae5b066ff398a3fd9bac7529ba66fb7a19e521279ced9bdc89e27166f32d68b299bbdf96757471f09d96c21eb871d9bac76657e4fb72d196ee5ce95d61ed8fb59b6d64e9b695959b9c34a114855d931cb5a845e4c684553573268b3e21193551c7cebe2d1964e1c796c15dfc92a24b914a5df66e304c8569425c17e016495742589559b7cafe2c882a59adce369ad94d59b6c2fa1d99d599b5c89232466d33d881e15b7ce3238d96dd1c7cf021d5843a1c74f033af8f0186aca7e86a65139448de99a1cb023d88f26209a4c235f85b69454fb78988eb63ed8f01410e6867ad471f410871d84cc7b684c4f031d58f018a9ce32343a2a59b3c5ae209662b281a6299b2c9ee46441d309ea0ca0ae811e07466c729fa2f59b0c20a9b06347399a3459b0da9e2d68ad29879d9285d8092311a672392a6262fca109432c0c2042494b3fa8cae2d18aba38c8a3a25290c9840c9e6211a1022e266bf1caa6bb1a3855d9add17a1ed908a898494b2528ef5256cfea4258b4634389599accad298766af38e8a3d9aac43a1c765df082a672465825d5d4c78e1e09751962e58a97794399a9c75e38d8efd9a8c0220098185401cad628090059a7c592163901d9a6c20208380599a5c6ae3bd669332d8cbe579668f35f8569792dd0a90b9e499a2dec280e849276863d73b49ba97e4ce66398976d796de5a38d8e325bf5e5b5c28e3a6095bab0a1a3d56e2dbea6e284926ea47137969e8e7e487127fa5e5b9a29e7a1c29e599a2c7161c39f859a1de623a59ec19a0c47a99fcbc2872667b20e8a262aa53572ae93557d5e67a7d58dc27d7667b3758dca7d366771508f2d99cda9e2b4a20a987631f2a0a31d99bc5321ad666b29c8a8e09766672f08bd2331666308681e573fdefa73f84aa7cc665f29c8a8e098626b29fa269996c2220375c4f71387ea1f69f177be9f0e28d9c49713e6561ff9f227138a367c5665771b9fde28d9ff17c6df1a1fa87da7be9efe2539f057c6e6521ff9f1a7c7894e7c566537fa9fde2539fe187dca7a87d480799487f62019f11994def21ff9fbd7b9dee61f9c7f61f988067bd5ee79949ee61ff9fa1994c7ea1f69ee1993c89603765df1e0a5dd992c9222458c3288e66232d68ad2988664702fa64301e810998fcd7e536663b0b482c652866370b182d252454cf2ae94cd98cc2c60b493f598bd19a40e8719432ca1e2cf90c93a8cea22968ead98acd828d0635b3988b4638d875e3f153574d58ead836c2768d64f072ae8f05470ce7e08986fa83651bf46f91c201651ef47b91f2016662708880f609766236a7a61e311a4ae21e4467119845205549b32b18b3e2118e3a26c661f082a115985c7861d2a615904cbc2904661b39f8e7217e66173988b3e38c8fc508ccb46211a1a5074c2320748059977c77a1e1941d955c3ae95563c72b0a3c585acac285a657f0baa5dd6b6c792)))) (q (q (q (ReplayFast.packedGroup 6 0x8d28e4a2fca10a8c549271f0a5cd233c2120b18ae22339f9228c81962b68b522e48a1628289a27968aee4058926466904e5d689565d5492708481962b68b522e48ae20b18a3279690162339f922688aee2cf8aba32b8fea287894a907892618c96e9233c1960898ada3a986be09a80e209881ea0b18ae22cf8aba28c8b522e489ca0848a162829e5a28f90ae42e8fd2876908e461901642980f245a8846233888a60592c64b290bd45acb3e2ae81ea28f8fd246197ea4ae92be42fe2a6402814242650a742995ce45c9541429d6f61b795393a9d0a639882c62b881962b68b522e48212268cb3e2ae8a322d48a167968ea64578cae26888465fa96f68ef8a1e5e950a70b18ae2084970e38e8ae208482c60658ada2d48b92405ca1628297ee606884657390a62684eaf21189a12bbd70a1b297692b8c196299cf5e84d4a1f0a18aba32ba0d690741970b18195268caba2cf8a3924acd7a35f96a9235c1068ee48cb628a4365cd48733a0a27d08cc4ba8b1419708488725d88216399823260c8b464b592d25c08e361b2a2be5eb88ca235981e533a40a456915e06590163fa8ae2426a3d65a4815e1ee82b22bb8685235ced22de82862b78a226a78b5a082a61e1778c461078e4a8538e1299888d60509006016822286c48d7251a2e9232c21221c976260c97028af97ae0a186ca38d821639982322b78b4660d8f6e1f0904e8ff9cbe466919e2ae8d0e3fa98e2607909a2498686082a61e170861a185a74a70e4873084970208982322b7821260c82aa38d88725eb88ca39388d639f81e298f94da5a48db235e815e60381922759c09235c212232981e2ae8e4e08c8ade08988725eb983238d8b4660d8f6e3988eb68ed954a1b79fda8fca6fe855917e19187c634f876676b969242684c612ea6bd232c21208c8ade08988725eb9a9e9878c468d28e4a384a1d121cd83238d8b469ad94d660d917a2de8e7e87688726078a1e836892a24b914a6034873288a1b28998886268980d08cc2125c082125f88ac660c894638d88ca55288725d88e661b28232988981d232c9ea2b186de03a8c9a4d58eae607916a6a7908e2354873084983238d97e227a8ac62d189461be88ca5eb8a666078e4e2118a3a3f491862b8909a16c8872822a072424cf6e36c8a6b39f94d9299cb5a2b4820a99c919609948cb1be8e3627a8ac62d182121c182769ad94d660d917a4629186470819642490be43d969259f815e0ac8a6629a94ca3a988ca60763172ca812a8c7426708986fa09962ef0cc96bd44fcb4644f58a390d8e3a62848cb2b18b3e2118a3a3a588c9268c92e05889a1255cb3e275892e21195ce25590a18a3cd8226f509f2b195ce4278ea589dc736888ccfa2505a3f43da2ed268c9d626855cf27a892e573566738d8e32599558b68399c61299a3d401c83a8a34efb38d95892b5cb522b2caca92b8ef9280ca022238ad68e09005858cc3e30a8911850ce7e455607f050822d81acf5e455605b3d7a3e15eec34a16aa68d5e9d7aa5eea73e5e95e273308ded75ac4867575cb75ea982a9c596fd728e14209b5c9f39986ce3a94f032d18f01725c79e1e596c1723c34e1095c5739e8f2d6d9cb5a39356771e5878e59d4aef1868aed429d0a642e567f6d987961e0967d6d9d7ae1eb96916d1cbbe10b5b3b7ee864674e5a2b7159d267db862271958df72da4ae842421308498b73daa135629df5a06a9c155f1c1f20dc577f2f68bee3a1a67924fc83e24f90095cbc6f6206558b38c972d195c6d25b842138cb821219598a25cd8aba38e94d21af86fe1bd95925e4a222399915a902901607a9b465f3a6869134657195a32e393a4360aa8946209a06a16d85ae0ab9c1e0478186433c0220554213195a32e43398a25cd98b6398821207aa40a1af86de20b85ba5644213195a32e39398a25cd8e3a8128e62728821218c861a1bd94ce5e4915a08587c263750cf8cb8e4e195a43620886f6209a06a16b9c9d40ac9c636c89b91c7c11e3ed46578cb8656628973638e8e4e2cf8aba3d898b6398902a08481ea8c586de56485ba206421339897368cb8e4e62882121c7502b3988e3a2ae86be1bd94ce901979245682161f0901640a9ff1084cade3988e3a2ae825a0418262564821208986de5e494ce9019fba1f097c51c7d8a25cd8e3a3938946585985e21189b28028632725465743382868cb871e90d8e4e20586f61bf86be3d8a3f65df81ea094824a8c2a3ce62997265e1958a19587c258e9a2668a9f226ce84520e4a776784577f3d890ce1c1a32e1c7a43639386f61f3a44e9ce8b025df84826ea84c212e9b667279ff27239d6a191a2763c55c9f9b197961ee96c16d9e05a727a03a768a6c619197395dfc71e433a73a91394c21bd8f628fda32e90d8e4e20586fe1af8b46251a2c6008802a01e808e02485fa5df8bc62f58be23ad837234e9b6634395ea1f0a4696d9d0127899f5a80e9da26d9a07e2ae8ac60e4a7455dfe6da5ce50cf8cb871e90d8e4e) (ReplayFast.packedGroup 6 0x57fcf6a284407f087a22e0af95fe29f807d6acc5c698ba215440cebe1d5a6a9073c1ce2c9910d08ec23a2fe49ab2b682362dc8e7e44391028ca86a22c68b922aa89aa6ac67df0fc81099f6ce668ee67d728a8aa9879cada87967d308880f684167cf80f9d5e1259e859f2c9fe83ba2e22268fa734b8bf9390cfa639067c71528c7e86667c330c887d9efc94e22e88499eecada2e740d72a0869a035672b30ca729431cc1a43167b731f80d5894c90e89440d700783720358aa99eccbc22f1847a3a18d7e15967af1948f15431c4aa431a18a0c4660b98292d64d08f524ce676f23fa76d5a6d69a9eb96ba3d496919ebcf563d396955a6d6c65af8f5a5a6658f963830d717d7e2277980d268cf4e268462b18aa7ae9ec864a1859c5d18ae7b69ee9d5a18a9d199eec61a1939d1d9eddc2670b861e70d67b39eb9c5a1899c859ebc65219186227e25c739eb806e01d9c719ebdc2e01c9d459eac69e64a67a702fa7a382e81899e7cc22194806e0c3679b303830d9e5c3820c367933f68fee9e3c33e00484459e2cb260b0636735ea14e8d9676f30c8cc5245cade401805a03d891584ae12a9db958d84acb5284aa0ba4de82c63da954d9e1c0be927676f82ea7670b29379774c3860ea9dd1718e6324f882ca5c05c3b9d99c6270e861a7485c63191861671867677579c8a1889f8d9d2db3222fa00d9d1c04e00c81559cfc04a00b81559cdc93a271672300e8046063553391b95319c7d4ae3ce94a99b8cf4e9b867173d38e3639989a19c2e7760da8c7e63366eb412a24a30d891d9b9c13211f66e338d89a19b6c43210880c20dd66c70a4a2f683a8aa664982c104bd18a43b997d01fc26a09880be01f812d9b0c0820c966b70cc950d9abc13211b668f3d08f4e5d142b309d82161e982b1216cb5e21665633008c66958667b302911a21290763f2447311ca6e211e6147047805a8518fb595bc38e95b662b33d8479989e6267479f8a18b9f79989e626756860a7ee6627181861674e661f0b2941d973cb7e09ea0d9532c6f6532658b09ea2fe0b0452f0cc852d912cce63378735907c9b626f889e061641b00d836d901c0b613c833d229c1f222963ff05f8a198feccf611c5dc32888a2a395468b39986d21a25c6b0788e7e11f8cf63c75c673b48f1d70fcc2e6d18cc570ac646192861670f9dce8fa9dc1570c8be21255bb12fa1c956adc6671a864a70a55a757095a61f3a3fa4e1821e56aa35a56e55ab1e19afe56a63fb0b190998fccfe22968fc58f8ccfa11d63bb2b0a4498e3c28605181528f9509f579909d61ad86a3ce8f565fb637f8df8f568e356eb5baa5898edcab29065f932ac9f91615cac261563a72b7a6258e4ccfa9d958d30ba98d133acab633a56af058815e5ab586b5fa8f4a61a638f60e8f4a62e638328b8a2a17e637f60f8f3a60e634b24ca6f58d1cf628ea632f30c8ded2bbcb7624c89fe2bb8e595e2cac25e25a3f68f90458c8c49e76263172a886b5320cc823a1615732ea1558a9c08e08c627f3b482862de8736728a5162a294d9898c7c689861d7388a6b279661a72cea0c1855ccb22fe566f38e966d836ca268df60d735e9cb5834c9e25f6607380e9e821239f0d2bccdca2bc605b1d397b57f6ce3a8d1578b2cca6ad5b9d6de5e28e3a5b95f932cc8a396d3c6da6d35cbf2b3891172dc9328e35b532dda0d16cdc93298a5b0b24ca391425c97e25b89b505cc1724255a3f0d68569628d07644249f724c89f68d0485b27f89322268b76223a2e23f48d2e216a0ed3f4cbfa8489b35380ce3a65f8e023f4582b2a382226c24f1b2cd8f1944bce1e44b580b29fa3215f7c7c65a457a730fa2395d7dca204e847521bcad28cf8a4e21b80595d6c066306830d5d5d05a3f64a53293a20a294575307aa2695c3c19655c4eab3988ea95c2c09686456ff43e91355bde33a3cb56eb1e797515aac39295e569f9a694b95a3c2f20bb87295a1c0969c3567f1578566573c0ce0dc468b08587ba1a254cf38da34552fc7ae5a753571f196853f4c6de3f44fab8988faa40550133988eb6869895625390114aec0be01651972aea3a545cc51a113516b25d961542fc1625ac50bb2b7a62601650a70338185428e05a35e8a0a2bf8b0226d8a9e3c7509f362a2f9424ce7e1ad508f0a1a175405cb4252f4fd33268ea13a9c8566a74aef2a18b292b8c20a0974acb24d846a33f486b3938b1e2c0a34a21a8c3a2644a1f4168fc1268cb3a255cac28fe494b42481e1233cd7e8be488b2979a3d1ddc9d2875421335e8a69065c196084820a2518b522b28ada08289466a78b522e48776311a76e20d8a221778ada09782222d48b7225242130b188ce065a136084888a6098f5e72d488b08482c623396fe79682c608488ce0658ada2d48b92222975e39986ca8a697de4278a0a602488b0b188ce08498260658ada2d48b9284da29a5f789ca3d78a0a3788db260a980a3988eb6573892e222909e4289b521b7895a3529546426a6e65a3494b)) (q (ReplayFast.packedGroup 6 0x2b0931e1d48e363d3a1a62ce918a46190ee43d8b8a27286f27ee86de4819d92089a8022d592ed1bcd31a20d883a1af86f23a892063258c9a72f92f13f8e4e64c686ca399883629293168ee931d167c0562fb85fe4a9931a00c8bda2f2804228c8e3a7728fe24a486ca1719f7a1bf92060dca24a7779d1e0cc837e0be92467b7859e4844fe34c68aba0158bee17f92a64c78b423af87521bd9f8a07a9e1a3f8960e4c55f8b28c9dca4c68e3a7ee9c861839f8988cc40a9b0618b3338c1a345a18a94e4d5f339a53d356cd5a2eb8d5d88ae22a8df98b188ae5666108f4e60d55c734c95c5881c53e8665dd74168fed6fee1062b7a2295b3c4ae6d756cb100a70d596c976a08412f2ce812e8db56536b7964b06a9a59433c11e433a49d590cf369bf563758d8f423d396cd58dd6ca3ce96c558bcf3689c42db0b68c6a881562b926a249577da7e0e49cad4ece3e611d8be217e50a32ca89628ba50572c889913d7cf5e42849b326c905659249b38d4963662d909a5948ada2e0807e2998b528a6819659695f657793b239886da26c821e9779641588cb5e9e055f78a695f5587ca161b955f784d95f63da909957dd626299962e2d48ada2e0807e8d3961e58a81964e6821e9779afe588a61657d5b9b8b0a53901fd60e01f48a788c88a548cc5369ab49ab08589a948bc22209a521f1719f7901fc07e8de42b3862830901fd21e6e6922e48c82b23cc807e0b293b16f3c4f67755b9b4879649570ce7217d54b701a95c148acd6233f522756a9aa1487d4b648995a6488921e0ac8f32591807e4ea815e48a95fa078a0ea57a8d7a1ee81926f386ca575522b3cc94b648995a648782b2488807e4ea815e59187ae48a95ea0898e7e1ada7263c88c8635e95e60649bce3a68e926fe8c2e6ff522b4898f3248782b2488807e4ea964652d9b9a56952273d38f3248982b248a807ea2054b70aca86e42685ae9834f777719bb21429e3526ac5c609d875252d42b391ba87ea21960ea1a901e59189aa57a8f32569833282e93aa1a287ba4098f760ac960e8de6887a218f4e415c2ca82e93b119fd05619f646f26aa86a1c05b9b057a46e57542b305782b257e8ed283a9c5635e81926e6688782ea8830b293ada1fcf329b3522748792263d3922d48ad22248a92310aec2be0ae8aa62c98f21a1eca068d0687730b8e46a1ccbd6331658b09ea58a6edc08a0a949ab26a86f642655b357f8d3926ae872a1a901e3cca87a8508b82569857e1f3a72635e89aaa1d879606485be56c9bb526ae14226a687ba1e8f3e3d19651a1ad60ea1a687b5958f5259668774eb8f524ec686ba1a96465928f52a1d686ba1ea86aa1d687b3d5a8771bf90998dee37aa1d964e3cd9649a1dcf4e3d096598ded6468de9651a1ce86aa1bcf563d49645a1ad64a3d69651a19e41e064611325da111a18cc328c3685f150a571a16c06203b68572aa869e5f168533168ca24418a42143911987cd0d63555ecb0e89ec9151c07a047a646151a7a627d81557b2cc6622f8c167b2911901cc07287c684f36b856d7d8c38a31980b67d8684b9ac895da11c8f6a0868434208f9603b54bb024887a52ea239a0fd116a0ecf9203b68373198fa16d7c0826d768330219395a0bc41e34e682b6288ca9a09c2c682e9481a08e67221d681f14f90a5a06cc2621396135848309424c6f642468172cc8b3a5ca627338c8e6289c614766f99aa3bc99c583fc0be01ea14533bcac638ca0fd250ccee25066ab09ea6a98c7e31e09a553754d87ae1ec938154dd3661f195359e3d4f60b2a0ba4d667530bc82ea1aa55c330295c1829c2929d44bb32ec8341821cc6a335850e9e35e9b79d9dfa1429be53e8cfa20cf5b6f6dba0a622fa0856b2de9a22f9ac975cc8be75c5c570daa5b671568132d58856264680f8119e861439e09a02c1823cb8b1e2c989c62a882c1531cb4238c94c5a01e38282d8e1a2ca6803041a10514bc58214b65a3033854a0d96303088a3018a4e17e339805e11e618300f804a0635e5b79693fe1d293dd796c7421d7943559bccd2390503f608966d2b9ca2a17f488b030a5a11c6cebe38d875e1b685c6399871a2b9a6a68ef917a297a2911c6ce661c694b6222903d60ad8224fe566f59b93fd4a0d2764a0582360894aa38f9495608ce3638e94995adc2c647a566f38c93f1599cb7a860518308891814d4c70289a532b796983a6088e3e5c152834ca928238f935156fc2ea0bb856156dd66659b96b556bc21a60a55a756d8ada8d395be56b8b522e58f6a3d795a6426642fa00a43290b9e35a00dcf6754848e73467ff7ef9d5e0e09e099fec1965a95b3b6ce8e9a3a4a02d6cee04a3a5a03156ac3b20e69cad453d5aa4539b39745c64a74567f7187a6259fce7f2184863e74667f374986267db67ef190914e7ee5a8739f8bb66a18f2133ac84633a67eb359a34195ac06695aa2c282c67e713d8d559f8e1da42297122988f119aacb520a981d302281d198bc3e669064573daa455) (ReplayFast.packedGroup 6 0xe08b1a2c58a2a28b862e1cd860265c870a17485d60058bb14aec07a2898a2e04792b94c8d31e651849a646531f12a84926644a7729c8a754c6c3864c5cc6a95392ef5d58d55497e49282c525b288a6f1495e22a4538f423cd9831492d8663d59859453d14e88a52137f3a02218da099453cf4a3d18f3e62b464345392121909c2e18f9c85461d1869fca625461e7f64615213453864218b863670d51d70c291be80051b70f891d542fce768a550b722d91dd3bdc2928d74eaf05790bd27ec9fa46d4e9f2ce8ac242d92ed280ce323ab49fb010883a20f8a0a26d8d3e3d7925e2f286e6495925a4928e623cd8eb64bb8aba38c8b42466919e32b8fea43d8a3a3bd8e9e3408c9627e8a02484525322f9b4946dd2520b2a0ba46d51db04789ae03391d9450cc0231691428b68ca1035caa6035471b3d487194c4c06a99e51df01d91dd48acece48a530f01da819424c226424530b305a7bd4bfc6ca9f6518b2cd9189481cc2648151bb12391b9307c93a9fa407330780714bbcf368b452eb38285e94b2c0825b252b3131a305134c4d293e413f04fa2214abc13e8f852a38dc804127ec9fa0105293161857a426527f152a19a2f4a53d2d5d5be68f486f2d5886d0d8e7520d852773d49b4d491cf529a9523f2ae9fd9488cb428db50333a09031249c79e249520701d885147dc19650051f30d686b51fbc7ee57651eb2d78b5a88e51df309a4760c251d7030a85d474c9ea34651cf02499b6262a4b64e551c715599d546fcc1a82c51bb1398112970515f74f9d2e3a39d3943acb7e2ca8a8e0ad50af0c7a1922f0802611e4f678618d8f306a5392e9cade040825d293c55295049db165a20e0ce494b52494a238c949d1bcd4565128e32514459f363a809015d2ca4d040431bc89da25298b601582aa47a859e01380420628bee2f2908e39192762934a630659305293c1626fc82ca4d0930606589d63cc8eee7029c163748825276cbee47a8bca252908e39198b601582aa167804e010815206292760589bf20b29342488876649f46f3252805647a86f229892e24b58a4e3b492ea3cd9205252c05642b89da2e98f6a2524ba742b92a2298c2c601549db01590ae84d894b0b292ad1bcc2ca015e0ba015419b6a994d9015d1ea1bc91e60158f4e47c405716786f247991ea0158032010804e06691be2b088366a789e2477997e43991ba43d9fd9066c6f247991ea1678ba64738a6216791ea42b91c61bc91e62e9a4e601380423b4894a07888ce29aa5ca491819a46d8db62b7903e47489da8139c0a13e9f45298d1f63988f5a20d9a9e2788a6247791ba2cc8e3a2554ba742b91c69b491f61bd859e1bc91e601380425cb882247c818a36d929247546f347c9aaa47a86f247390ae47191de38c8b423d48a4e3b491f63988a62465915e3fa8ba646e4a631b691b91bcd0ae47191ea6aa8b52477a44e3d991f22ae81ea47d8e623cd86f28f24a5b2748b362968a622e290ea5c451d73ad8f3a27891d6471924235291b69d185a248f52432cd892e267a7e23c490de2968b8948fc4521595213490884648f51eb4ac91ea48492b247a82c662d92d94acd0ae86d92b1484c2ca4ce50af48490ae4ce82ca82e91e942bd8b642b52cb38c93254a6c5b605552134b290ae62d9212167805605892ee4d28f624bc930e4a652f31bd9a854bbc2ca48452cb42b92120aa859e013804206282ca05887b662d88366a78bee2f29326391934238c9bfd484d0ae167a0ba62d91e64b291f627892114b2e0ba20d9a9e42b859e2fb804e2f2804206291f239192c9484c8366a791de62d91e63d091f204b92114b2c8366a791de38c8a663d891e63d39c1e903816616b91b54a9de72790849e736521382e91b93bfce323bf51ef2b7966542bd0ae4848a662d487062f98bee84d8f326aa8ede973a3525ad8b522fb87062f98ede9738b8200c805601380424a9930a06591ed4a9cb522fb87062f98ede97382c647591f698591dd484d0ae0b492114a4cde2373901149cde867c4848e80f521342ba0ba4845247289883a2b49665484c2c647950af82e92da47390ae0b292124b550af473960e42b4eff3bf8fea88652132e09207065a3524b051db155818d462cab284051879899186745a7f1461e62618da7f142bc2ca4b5501320d883e3a8cb5e2644a4f2dc8b520a1a0d9167c59e4b282c682e91d9292cad2293459f4c7931a29293163d3859e3a886be3f8931238c901207aa3c68f393223978ed23d88f21404cea21af8fe24c69312292931616782860a98b5e4bf90129a19321404ce322ce8f4e2b090113f8c8366a74ea320d9a9e16782863a881ea0a98b5e9d185b62064ea34c6931238c8a4a4c5a3b642b908a65b8bee2f28e463d38be6013804253493223eaa2d220685ae16d9246063847606b85166eb4a4b167931a20d8bee2f28b523d9a44e4c881ea3928e623cd8a4a4c4a3ce1bcc6be3da8821167d2724a9859e4c48bee2f28fe24a48e4a4c688362929316))) (q (q (ReplayFast.packedGroup 6 0x664997a005991a28884024b2824a412999e64499863bc86b107dc016646860607d840265d4063005991a131806107dc016646861a18799125a1999d018c01664682b611781f6632801664682b690a9912018837a0f383f60ff995a65d998e02b8c660b8998622f80ee3e38a420d0865a198a1fe65c42e3005916264642b707d8016646999e0ad82e20de83ce0fd83fe65699766638c063a589826638c6663280ae661806a22fa83e32942e3005970a64642b799a81f7005991a7e580161319919005c01665d85d61f58a2663f81f606a996907dc01665d85d61038a2663f806e257998e0ad85b60b8995a0e280b61748fb23f281f68a842e30ad85a20059976175840e693998201b895e6638c0e0ad84820059976196868e65c86220c48fae40082e21c29979315cc669014a27289999e1758a2a28890c63944a270ad848201b895e6638c0e19483123f090da3eb8a42175801665d8c566618a266568f8210390353e0c95e6638c660e285d60218fc24368fae2908a2265aa40663f90c63e0887d431cbce4ae5037257998e319838a40d98fe02d833e147998140dc5d6021895e66380be0428f8322a8d45289ca2628b85d602182ea030805a05082b5351cc0e0e29035315c2b6120806e257998e3038d45257c5d60ad8482288895e66180763098c566448ba26678d4728d86520c48fbe3e081f9315c5d6005824a65d4b8f2c6a325175c5d666281ba63245d7175996a37798ca6638b8e66398ca01983ba1748fc24368c0e315998a351a5526664c5763280660ee85d23f090da30385d665a82b6005997606998fe13399929588ca26568c560f7a205351c5d636e9969175d8ca17598ca4318b8e35150c763290c6351d98e36a998e632999a3518dd666850c70ea806617481a263f8fc24368c0e954999a476995a40dcc663284d4701983aa1748fb23fe82b612087ee6604b1313d96a9174c2b612085d282c47d709299110adc7d62c482b62be8a723788b912e3ca2245a47d70ad87d62c48b162a28f6e36d8f2d2c4c7d66688b122e38bb3495914e8df982d2e3cb162a28f212c4cafa29c8b951fdc8be4c447d71f582b600599762c68b162c48a8a2be88166608f221cd90ea668997a3ba864a4ff97461ed96f11f5d99e2888e4d0adc2b665a46b328d97290adc2b666383ae65e849e005997640786fe1ff90990add97a127801665d82b6656837e40786fe42687d666042b765e849e00599762c68b160fb901e0ea98ca64a868e660873665c86161c295c9005c01665682b61ac996a0ba87f663f81b64ae98c91fdc1a206c98ca66286ef01e80c20fca5e11acc2b665a83a665e849e005995a0ba86be0bd86b2135901e1bb84311acc2b665a801665682ea1ac98ca1bbd2ba06a98fd1acd98e0ad996a65e849e1af82f628880e210c934222f99b666142b7005995a0ad999a46d98ca0ec997a1ac99a21fe8da24c7807e16d99a265e99923bb85b255446b30ad8db666642b70ad82aa005995a66082ae53498fd0adcd3e1fd82b6005995a1ac8a862c489c6259998e0ed86ee2c68b162a2995e4438f2e4e047f70ad86b21fd8b8e2ec98ca0ec90c656195023519036376998d431cd3e2c58d432a28f2d2ecc2b61fd8b8e34f86b2005995a2c58a8a030a59e31f998e0ed8f2e5618de2662899a92798fd2e3cd3e1ac80166568b162a299a23c78b8e9678c7e66383b63a6959d2e3d97a6688d3e2c58a8a3c78bb22a18afa29c98ca01983b243195866648dd2371998a2e3892227789e255847f7005995a1bbc3e21af826b2a38a7209a42b70ad86ee66886b265e80166568dda66383b63168d4244483e21fd94e5444c3b640dcc0e2ec8a224444d43376998e3168d4240d511363280669e68fc24368c9e3288e9622a88be667817666150370ed8c0e65e8bb23788dce662931e66483063f08f8643691d232846ef1ac997a005995a1fe86ee40d8c7e0f9a59e63283b25398d4a55050376638e9a98096951bbd97a1fe8d3e2ec80166568b122a189c6259998e30383b63a68c5a327911240d86ed0add9821ac997a2c68b162a38f0e1cd99a20ad942a1ec85b6373931e4e154d3047a81d50acd3e2c48a864ef8d4a50a8de226d534b242a6411acc5ae65e801665699821f48b1a2c587362a3853e0b098fe150999a2a2a67628a8a2e1ac86020d282ae4da945a0ed8f0e6638dda66846b366087d21af8a8a2a399721ac870a197974945ac8aa22f88c2661916a66253432ec8016656a556068999a47198fd308d98e544999d2ecc62e65e4ba330b9dc11adc1b663245d706f9989174cbfe3089dc2667401728880163098c1a66199b666440170058fca3ec8a8a1af8a8e0cb86b61748382288a7960c1807666199b64c79979005ca8a1af8a8e0cb86b61749982199838228880164008fae175a2a20d0998e2e8a79601d8066661895e63245d70e08a2200080ae9e5a79a6328c26663895e66145d3182a38265c401765e99821998a8a1af8a8e0cb86b6) (ReplayFast.packedGroup 6 0x47991e28869a9e2b48b5a9ac820a85d827e0a0a76a92b90b9886c94a72561ff5ef81965f2400f0038b29869d78e1e99ff5859d7768af9715845c6de5c56113844819683361130b197f951ad46a2119499840d7fa065982d837c7b61e797b5836c1aa6fd604f7c481b66cc5fdb135a5e68e4a25d537d4de7fd4edf33d8edd3bfce623ad8efd7e8e5d25105f9f660a17d7e1c39273140974c7a192025825947cce8247c5f471efa225638dd521829f8562ee1227d1516746798e24594e3b38f8e3a62e5c97393a049705dc9670594a57e3c2c650e5aab0df9d5d24ac3166aa4163057816224a5f8b528942e1c693f57deccd602b8c6a1439f6f0cf97563545c9f3a59f01419c6ce4199c9d7d8cfa62645f478f487356f1c1666f152432749241596c09259649ab1e989a9792cc6a9f95e270e1a5696accec66ac582b40f9829786d65e92e4acb3b68ac9784cc0296c4e9f3d38e9d58bcaba58b40d72a380d5777c3a29585c0b20e9c091cfced21cf4f8f0198f8d4c2c06a4c25dcb024a111307ca063075dc335b8d6235e80422fe5db32efa7b1764e7aaa135d6b24ca7c974bc06ea0f5d1f0e8a85126acebe26a55af2a695ad6acc7aa6ac5d173039f61742cc3aa0b4cef146a5ad1dec9ce33b471b1de871973cce8273c500740189215adc1f25ad5cf32a78e768b95ce326685264c556af5ab93d2059948565ecdce7bd4d67089997924ecd661188939702cbca2fb9c09732d5e63cb4af38538af1656c83a20f9959362cd8a8595bcb7ed9e5e1469bc972fd6ea7fd5c879c8a0dd71bcdba808423b848823970de5223945c235a997760cc9571707c2ea0bb8559235cade2355c171e6879e4f35c0b544883e8e780416ebe012752838a77d4a3f9008a3d6d3cd7a83d5b4b5278f5652a5aab2ef8cbe9b65aa77fd87e27ef5a8739f8ed23e85a3f83785f94ccce7e4cc459f16781822a982bd675cf263b3a6e5545dbb25459e351f5c7d66ec59a33ca8f262a9a789667e2f62a9a2c91cfc2921cf599b258897a2ca599363f84d5178c5e213550c77db9de219c9fa1418d062431598f9ad96e1662c37e752493b24e8cfd661c33278459832c78b221cc597b08a816a0af5977009847d3e9cd263e959738f79695656c9c601058732839e255fdc6fe9d654735fd94715a1c7b609d8ec66565213484a0227f3862e18c9d8a5a19c995fdd7f60b298715fdd7f651ce0ba51c57f70b198b65fd596b1bf8819656c7526ac4e8722981f23a1593f1a7869a22956135849205480c2e60baa4da246912248089f2482591b17e8629644e25a69f58ff0238325639c2f20b98629632db3275783ba80c58bf797850a6f2574b84a974a553954a3d095555d2cf5a3d195955aac4867a056a3708864e74352a74a996aa12496a15aad6aa75257473828e855cacbc6a1c57136b784926ae56cb79f85026e856b7544855d586d61a74f9d120ef9a99586d61a6c483a66bd561b0ec96195aad2a61229d015a8de721219efd5a5e6fa5a59d6a7c456978f6848a744565f20e883e26d8041576e42e576965e12284a6738565f742849a73255db90ba43212a9e4956fc406870559f5d3941250b87aa5295587049847954dd92636092ae26e553354c9d2679784867b8553354c9e321279ccd54cc4921229cf154adca672a848a72b551f5479db61219dc5547c49e1249db1544cd82010a605537d4de9c093ce1ec94a5540c4f276d54e3020a1c9537e70250b54d324c889951bc7aa1f093dd50ac0820f5a1914f1cc7633153430f6a1c14c7c082864531317d85f22f8804611e52f312ca4c1495ceca3828f2d474c1f2967476f1caa2ce1cd463f7e89d42474863e18e9ff21db9c6d474dfa2750860a7e0516b54d94e1196d52a19694dd453cbbe2f4a4a1444cb023c7510f543952254c937543aced21cf50c71b5857e204509315480be26b903704c818d400d0021e6879e4f150035a8879651b4fa33cb8db63c84f8f30383ba82c4447335850e1114f8361f8f3e61e4e53135a42e01f4d8b3b28ece362a4a12b9df9e2b993d9329d95e6fd4c233198e41301c6429df91852edde861419e09289dff62899f8d2dbc2ea0bb855d19fc6c6171867d2b9c7a61eb965d289c7167a1467f1e8833219f46b71ad9aa120ac82a9c949db00e802a0988b6e096482b1bd90924bc8bb620a81da46d8259260c0b631984f23e846b71ad9df9257cad284547f3142851a78047d777185267c246b70ee9cad1acca2e2b94663152a6ad196d5021f093590b8c4f60b8461b23da2a9175d51e56187c24dc45d364b83ae67d44ef13b83ae0ea98e513bd8be0f1993d117c396315434313ba56d0cecc5a30183c23a58c9d0c4c3d696742e331a83390adc3c216541f713aa559018d8a232840172c68b161cd8a2a28b85fe65c806265a86b6018996a65e8016646a41666484a602382e688c92ba66398fe07d82b665d87f20f082e20f5995a31984f219889d90b8c06265a998e0f08016646a70e30842b7)) (q (ReplayFast.packedGroup 6 0x6fd80c23909e0908cc07a9cc9e860f885b2782815639090b9072c0aa80f86e22e09f1207283262eb837a01e9a1a68882327a1887280c83960f08bbb7829fbe0308907091810a2398906a154873334890a4d28a1a99180c236a89966fd9e0a81191ba7759e490c9cb820c9807a08c9e8637ea0227c4a03e947840a803894e37c9f8a27894ee360956d0c9df1201e823249c832622a890a2eea0d90c9c07a08c9e867c4a03e28689965fb9bf60c991ba80c8dea3f98d723608f7a0c488710c9c40a669934a36a84ba030a046a038ca5072df1202a9a1a6889d5e072837a0e983ae0df9fbe80c9e0a030992a9ea869a894a641072e03e7c49d5e02a86e20c981ca3174c6306c9bf5317df122ebc1c280841cb22a84a23069a1668789ca23d890a803a03201d830a4c38fba3f08ab265f8f9e3e190da43790e63288caa43d8bae3178c6234590c265b9196072863a07b432780f9f1275784a20c9a02237e8e8b947a00e25389f247743272e08a1a80f807a7c49d5e2658326938968a6fd4327128a51e36aa00e811830a3338fae4359e4a78280c29f740ab02a8e8a0c94ec30dea1913a2db3280f92b280c84c6023a7320559e860479bf687a9e0a1429eca39ad1628034c230f3a191238cc22782432b069a0210c9c0aa0239b321b89f120ca837a0f1832680c432b023832a120a2c649c484f120902d0cadf126cc8b8223880b27c49b3221388aa0ca8bbb80fa0323009f12023811e05584ba7a18cd22409e0a4768de9240c4de3198ca2436a791213df122139b31238df126cca03e02c9f122e09b322ee890223888aa772a00e01a808e36aa04639a9e0a0f6a6e939ac0ae2c4a83a3f54bbb30d808e2868daa265a0463338abe78283da8924abf2c4975679240ab6cc86e202a97d1213ca1a937832b0689bf502cc1be80840ab7579b3280f9a1a6888abe12084967a1812602a837a63283860ec9e0a7ef8c7e14ca5be09b836a1a394c102ae03e7578abe1259e8604984827e6a0463069b3202a88aa02ca0229cc808a0249c8a377a03291fa55274b80a602b9bf6782a0caa0740b31259e8612089ca02c81a66fd40b30499f9a0ca853633ea34243340ab80f81267e6a0463338c1a01982d62e09a166878e8a808a732286808a0248dde2659c8a803a03220c9fc222f8c5a441910a74b8bba4358fb241d80aa02c8d4e5d6a79e2138e6a3b086222ac8e053a2c1267e68e8a8038ee3024a7313a2d67680f89ca253930a55690823798f969cca1020229c892afdd5e3069b32670a0228448d8e81a8fae3f09dca02490d63e190da80ca7327a18abe22aa1052afccd28088b828828a1a8128dba265a0e68118b3a3b88c5a954a0e23278d4e2af85163a29191844cdde63261079548dba81161030f99e0a02ba85981ae00e8089b32306830a3f090da7f0cdde36ea03281188be95459c37579b326869a222729fc2803809281a837a63283860eca86223e88de7829fbe9928c7e035a1b21a7a7765f185a2670606b0248c1a6cc8d8e3f08f865f7c9ee9cc97de3465fc37578c1a6cc88ba253930a477907e632912a96c8dae8115f8b13984de6fd9e0a0f591c56d7c48245844cb31084ca6d75cbf1209f95708c482872585b22d88495fbc08202fa4de10281095f7ccd27a156a730fa30d59dc8c222ea032a18a00d4d5c38a80c4667199a2a11b8e1361b85247282818942ec11e6fd4ca77828cce4c54c731bf882d252d43e4d597ed1abc6ae491480722a8a191b8c6e286d880502ecc7202e833d21cc45e78248071b8880621c82c6840480721c8ca68dd88067c4947651394a65288b46252900e504985a6a9494b388a6b22524ca72019f1221c8ca684085865a94ca74f38586513487342e8807201a37616b88727fda1021e7906921cc28685da219201d67616e97de32988725f78ca68889bf66579e0a708819684a83322014ca732998371bd8821329d376504a1660cc9b32782819e32957df4f396a75a981965ae56777fd9cbe59d81e270597de60d567759da10172fd3ce5139c161e281e250459a335f99a15f4c1b67c4568b06a9f11581c482055529b9e19b312d3c27a0ae8b4e0a98826022811e4a654df9d2a0312e6ccf69b946e382e86e11e8d7d25e587a25b046e32e686e146ad1aa057968946ad44605993c141ad87e06598b1201d776065978d1b8e1368449606537944e529949e50b9cbe1e1a61246a906a1b89f12201985b51385921be93751b8c57216a88121b89375581e112527944e581a1427e294115c3c5aa1c0560750b944e4f3877e7fd4b9b84d8b9a53785ae42edf1220b86fe07081aa06da0226fd9b3202f811e7f048731bd94ca20b85b616e88723d7d70e84a48737ef8872585a00e616819684548730899a1a6888ade9f48872841836e4c7a7fd2e6d0ba3d78b525818a7e2e6a06a0649bf606a9f1236e8f29859d37650493ce693a24142ec82a42ea1fe869882a42ea1fe065a16661e585b61d989e2119859888c2ae7fd50bb) (ReplayFast.packedGroup 6 0xcfc4b28e5411704592b2004411780fa04600480aa0459b321059d5e3068cce251833e7a186926fda15e1124693306a64622a88fe803a5b201d907a212433f7578c1a33389466869a2212c81262d7826e136853614c9bf67828c6a377a02296c899a87c911d045dd5e306a04600480aa0459e861a49e0aa0380ae0e18c6a6e6833d1a4cc1a25189666fd844a3fb8f8696c4117306801212c8116782838694e901e3eb84122909fbe1a49ff5045c12600484b202a83e614c901e11ba5860ec9fbe1a3a38d004c0aa2519f1281380121b8a02204589820208c42234a03229b84820c8837a0f59e0a214898a80348533198c0a22d8ca2441910a2909076117884a6fd8002649885129bc6e280888d280c8982045801281380aa7c4894626284d2803837a0f5840230288b67828a6e3199e863289f8a2d5d1064428a4241d833e0008849260c1161b8a02200480aa75788d280c898212096961769926262a3de7829bf680384da293c8b674549837579f12234a0320eb86e2808801202a894626048d30048d96045c6e2808801281380aa597811612094e28119f122519a1a6889d5e5a5898a803807630988d280c83ae046c8b60468849234c98e25b905233982ee8f7812601e898a30a82de15a80be0a5a2b23f48ed631e9d6a9e942df30a82ee8f780c264a88e20b741171b8a0227c4a046004a04e02a8116234a0322939e86335898a134a00e0de83d622d8c0a2409e09293c116004a04e02095b9045c6e280880127c480aa2519d5e045a0320eb898326290b6803411775786e28089f120458c610b7c07a41482962d541177c4a046004a04e02a89462609e0a0df898a045a00e7a191de22a82dd045c4c2407841a04549831b8965e004a04e02a9a1a68883f264a82ea01e811e991822e23a890e2aa8d2639da1551b8c6e200448e30fca7c5004c8e237e88e2004a04e02aa03e80c8c027c480822519a1a688897a25da00e37a8a4e120927204985da649a51633c9e0a6fd847a0e5845e26082863f290a241d8ed62eb92ca100970a812a0be7224baf0b99fbe6ce8c4a5444a4f3009f122518a4e782839631980ba7a184ba29b84024074a6f12e8115293c08203083d62838109287c48286448e300488d388ca04d0cdc0be04240bb33484de8eba791004df120048bad02cc9f69e9401380f9f1275784a2306a04e02a894625da00e01d801280c83ae46f96123f08a323e190da94b8d223278e327254013757807680f9f121288c1a6859a1e32586ee782837e46f91de5848fae3f08ab6290a1be3e1a5b281183367a184d6137901e97080ba106801202c9fbd0cdc9ca0389a1668790926fd84f202da40602e833631b88d242190c219d9ff5214c33e1379e851b8c97e02a466f3218cf226b8a4e2d981e236442339d294b6046d8a295441177c49aa6207909902cccd23058fae3ef8fc2290a1be41f8f860cda5c243c8852347866e19a81160468b423af8a6d02ac6e202a823213380b201e815604788e280881ae6fd48e33748233905823121cc996201423302c82328089f1201e8872055811e318487302c82328089d5e7c4807a12084c20509e8621ca0320eb8a1e22a88e2803883666d8c3e47a8c5e2ee9e09317c3ae1378b112eec2ea030a10a9a682a52c4cc0e3198d46441910a2908fb20cf800282c4a1f0eba83280388b623848731309e86120a51e8038872365a04521cda1a688887222a88ea24388e20e9837e7ef9e0a9ea82462aa48e327b91dd21cc07a0b7837a0df810a0309e090b7c2de3eb8a4286fa0861129e0a6fd83f299142337579f1201e8b8221ca2c608c48732e084c208cde8608c8dc280c8c0e0eb887222a88f6954a00e4428fb20b7487313a8dc280c83ae286a832265a00e8388a1e0b740b390580b1072c99a4c540b3757887280c8c0e63281ca8089b3202c84ce6869a22238891a0248c3e47aa2ea3378d39238c8c25a98da2803a0463168ca2442907627b94b521ccdc602c41cb37480b39059b327c480b26cc9f1275783aa0198dc280c8c0e07288aa21c8f8e0c384825a5a73e8b1a746049a3de9d7802a02282867229c3a18ea79e7efa04a8b58c3a384868e1a59046544a6d521ccc0e0ea8fc2436a55208ccd9e81141cb7578c0e6cc9f120ea8d9e81196a6803a74a95491064428a423ec830a06884825a59bf63578b1278240ab1b880aa0728f0680f9d5e08c8872238a0320e29e0a46d8de5238dd5e21ca0220de807a9cc9e861258c1a947a00e01d894e23888aa212907e44a97dd238e51e803894e01ea7327a18cd29918dae6fd8d1a856a04521cc37a01e9a1a6888dde80c83b60e28bb91a7c69e2aa423380f807a9cc9e861258c1a08ca0223a2a03221c88aa37991b67828d4644290fa5f7487380ca02280f807a9cc9e86334a38a16c8de699191b62389bf508cc07a9cc9e861258c1a3348dde80c823222a88f68038dba0c2a0460c9cfc2436a55108ccdde80c807a9cc9e8636ea0463168232991810a))))) (q (q (ReplayFast.packedGroup 6 0x3b984423939e0510fddca1208e5204982ee198830a10f8fc23e18c5d198db1a77c8fb602f84f627e900a918443f3068cce120830a2548fae3f08fb229090d63e18ffa3458ee61109962659843d110cc6a13d82e2165900e354443f39481266a88fb609ea1b67f6411737a812615280ce9f1843e0fb811502ac01202a86622ee894673d9f067c28cce31b848266a99ae394812629b844231ecb5e09b44437c18cce394854a1109dc529bca6e7bf4c63054807d2eec6622eb866200480aa0548bba01f466300480aa258897a06d894673d9f067c28cce31b82fe1209f0633399aa66b8e5204986623189dc531bcc1a94d8d8d318c44209b4663198a53e31282928974c5f306a5b102ac0aa37a4bbb1288bb921ec8aa21e4c4b15290a502ac0aa37c4bbb06fa0152ebc1be7524a6f0699bb128cc1be0689be1111c1be77d40ab00480aa06d844601f9f067c28cce66a99ae3948126110a5be09ba0ea2d489832098bb122be0361289d55110cc6a136a57a110a4fd214cc6a4bba5791dcc2ee848a629111ddca12081b673d9efa7c19f0a01991d630688323338fc20b68f8637f85ea19e432b3458d523cf85950bfc19e6ec40ab0048e520bf807e0ca9cf67549d5672b8c7e02a927e6df8502111a4fe3c38851111cc7e961836e96f906e53b803a343920d02adcf639480aa132432b00482fe01f8e520ca877249f8445214e2c6008837285095a2343957d1dcc01201f8e5202a84470679bb21289be90caddc61289dfd02ac1260fb854a45180aa43342ff00482fe0ca844519dc30a1dc87ed111c6761208446004467b7c19f0a7c38cce3b98d15111ddca111830a3ec8ffa06786791b8c8aa331467b6ec9bee1fb9bd90cace529f183290bfc2fe0cac1b677142ff0bf832919ddcf6132c1a26df44477be81a26f7432b06781b66ec43072868bb2982a3650bfc3ee0048e52049854a033843e045e49e02adc6a282881e2ec401302a81163688011072c1ba80840ab045801202aa03e072a0320bf9d5e13183067e59b310c1c2fe75784c625183067828dba8089dde442907652d8e690c1c3ce4719bf60699c6d0bfc2327a18cd225184960bf9b3246d9e0a0e291b67828c6608c9e861258cd23008d1a4479126290a1860a691be0c18c9e000806e8a89c8a1b2824a7ef42ff300894694d8f8d08cc53a33c833d072c11636b8011045c01202aa04604581ca1329b3208ca0320bf9e0a0e88c5a6cc8946262a00e9d28c0a018c06252d42ff004811607283ce13441cb04580aa757823280c81ca782897e26282fe808a00e41f88b64458d450bfcc0e251897e262a022803807661641cb811823280c8c5a7578c0e045801202a89460729e8625f898a808a00e01d88b6212907241f90d64458cee3289bf61b898c9072c1ca04542330458dc600441cb00485328f74117811801202aa03e045848207282327a184969bb42331209f96120a03e33389466869a2275782d630681262d7826e136853614c9bf678280b631a823280c838aa0d8446952a00e3f2883243e90764348d124818e2628c9c9508cdd5e2d784820499a1a688826e14c9e0a31a85366fd80b67fd84da3068cce2519a16687841608c82fe9ff8dde09582468088c762668d5644e91363dea19e43e8346344867619e86720caa76e803432b0b58832481884a4348ab638a88ae3ae8e0508cc0b63068cce251a54a3f28232111a00d08cd07631a82d620c807648190d2214a58d072c116120a04680f801202a89466cc81ca0ca9e8602392b280c8c022608ec208c49834aca03286389760f3a022234de0a1a4c8c2747432b6cca03e333801202a894686b9e0a0caa03230083a208c84476869a22111432b8c18011072db320458482811a03e333801202a89466869a227578c1a1259e860ca9e0a0e181ca80c8232111c976111a0227389bf5072e04631a838680f81161259e860198c1a1208cce02a86926fd8526963a54e3f288d28038976072a021234d07680f8c1a0b58cce251883248190d2214ca3238b8dfe84ea0491a4c01202a9a22686844614d92ae3778ea1111c53604984450cae03e0459d5e1259e860498c1a6cc8482811801202a89466869a2214c832a80c98ca11182336cc8232803432b00489666fd8dde0ca4447261826d045e04680f8cce00480aa251811680c8c5a784911e449a1be435a19e1a488526cc88d278289827a1a80e11284463559bf604389969e949830fe96ce12b8c4a313a04a803a0be5c29c89234c0820fe9a1a688a1ae0309e861129bf6881853e0429a4e0898ade07c48531a4a04602a89467849126867911e29094b68038852782911a1489ff5214c0120f384c6863469381180aa2519e12449a186447a1be29080127578f8e6cc86927a1844a6fd86e2782838a82146e314f83e202fa49e27da6451a4c0aa2519e12449a1867578f8e6cc911e29082ee1a49e0a0e291be953830a01b9bf6803812672280be20d90091a4dd5e3e39b3200483e214c800a) (ReplayFast.packedGroup 5 0x2a837a07183a61329cae940838e7539d2619e9b7e1bb880b06c9d4919ec0be4d28b2d132c01207183a664b993202a837a394859675383c27498676752880a2ee43a700480aa0de8e520eb83a60df84ca19e9b9677e9de21bb88af06c9df51bbd34a24280c684d824a286a6de271467b0048e5202a84ca0e983ae0de85966f985d267e9fae19d81b28044677030807a24145971bb8df1132c37e0eb837a049a6461659dfa24288ad10fda5a06c9b1d0acc2b269f83c675342b30eb83aa6c841c707182b20b6c4ca69f42b307180aa0ea9649071c0aa04580120de8e52049854a312a5a2033836e08d8bd26bf847d045d5de0ea837e6a840ab00480aa0719ade0458df212082b266a99ae394812631e812637a86ee10f85690acc07a8b18e51045cdf202a81c66b79f067c28cce73d82b20459bb237a9dca1bb9efa19d9dc50accc1a251897634682b27be411702a81c66b7801201e9f0673d8c1aa119efa0c28fc23e1867a07180aa6b7801201e8e52a119efa20c9cf67c18c1a7c28cce37a81162428c2e77182da99ca235071c1c637c4bbb06c9b7d2cbc1c275248af0709df5212c1c2805480b049859782e8c490cace9a7ed41c700481c602a832a2129a7e2028595212d94a1208e5204984a267f9b2631e880a15a86ee37a480f0fa881d202ce52049843d1fbcc2601d884a6288d4510fc0be27fa7a10cac01231881c50c1c4f695241ef0ac8c5d071c32a07181aa6fb41c702a832a6ca80be0048e52049807a22b9d560bb8dea772890a4d2a00632d8cbe10680760c2a67284d882e3ee8f9e0c18be6016900a0719c82904a7ee07b43070bb83050cac01202a8e520ca807e8b1807a69f84a26c9432b0ca843e165c1aa6df443f02a832a69f80be7548cce00484823948dea045890a4d29cae1068c6a13da1367498a1a20289961658d564168ffd0cac48200480aa10f832a37a46633168c6a77e444306a9be90caddca11086620ca9bea8008677953a2c20c2432b13d8c6a7728c1a0ca830a06a9bdd198ddf26e5830a1408fb23fe880e165444377286ee6c6830a3ec8ffa1fb9b1510fc43e02a9b2602f84820048e5237a8116772934a77fa00210684f60c29fb23ec880a454443f306848200480aa3948dea7728116110843e136866231a832a0c291be7f780021fba20e952432b3338fae3f08fb24358f863fe8329198ddf219d9ded110ddca3068cce1208b2e2d682a271c91d63eb8fc23ec8a424358f863fe8d16)) (q (ReplayFast.packedGroup 3 0x1bbc3c60f09b0519ec1b659245973d48f5a56441c75b284ea1399bed02cdb220689be502ac01239480aa0de81c62ee859619e9dc69409f021bb9efe0de80b2241c1ae6ec40b304980b299146ef66a99ae054890519ecbba165801202a837a19e8e51165cdf22ee81c673d80aa0de8596771a5020e09f027b8934a02f86ed165c1c62ee99aa66b9cf602a837a16586767c083b67b84bbb0719ade00481c63949cf602a838677183ba7c0837a9f182fd071c0aa16281c5241c12631e934a02f856919ec0c201e81260bb810a27d8042132d00a8cc43a7128a025071c01201f8152) (ReplayFast.packedGroup 0 0x2eee1be82146ef1bb9b220ef9fad))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,16172475043465),(3,2310084218940549592243),(4,67174460),(5,55399466),(6,14311925762056),(7,26757124263),(16,105667),(21,7895894081202784),(23,4511425704497862283),(24,970295056187289522185),(28,22280832846357),(31,45154860),(37,24741236901),(39,28507736741),(42,9023586211809340),(44,8172550771210289),(46,515680534697786913607719),(53,8107686178672279),(69,5851894030295593),(70,1025689331948080877572),(75,2310247732943550005),(77,4512023976665494671),(79,27702433451),(88,8988468927544847),(90,3500961729889246852),(92,3735818307338051204),(93,32939020485),(94,3735817413582200452),(100,27694546063),(101,8812358572575),(102,34288006815),(113,8385581942858287),(114,17620136917001),(115,34426678943),(116,26080788117),(117,7985977137737),(120,34426681015),(121,12252775786643),(123,2003438563062992933),(124,8142874722520726),(125,10492577332614666),(132,34279880375),(138,81555),(139,6838365632402564),(140,62743211),(142,300138674135202012910626620570),(150,48310408),(153,14868013197448),(154,55406728),(155,4006951485453719178),(162,2310319747458951702),(163,27824827531),(165,6838640511356036),(166,203625),(172,8174062588158505),(173,5480075911661640748),(174,34426666638),(175,41757838),(176,21381065870),(182,5780013457629732),(183,2199440168532126289545),(184,10351840516657191),(191,12113702576137),(192,2273154983608525869206),(193,10351839843208710),(194,20075359784997),(195,10280715587439108),(196,15828877396617),(198,44124717),(199,30646816933),(200,15691170269828),(201,10316663003058216),(202,4293909650802790972),(205,13766481482372),(206,12674429056479793),(207,31453437099),(208,10351223251427879),(209,10351222040579590),(216,1144975072032375490286724),(217,12530342776454),(218,15829952975015),(219,15828877659782),(220,15829951401606),(221,15829952974470),(233,4259567977453869605),(263,125675),(267,64343780),(271,7328125829538312),(272,16236883769393),(273,7329764893543433),(274,20493313791503),(275,10492234943714826),(279,20217631886863),(281,14043917932164),(283,12805221734026),(284,4295672793815668390),(285,16103756617354),(286,16105367230090),(287,16105367754378),(301,31856088719),(306,7226149636213892),(308,62214309),(312,8601365692082223),(315,8177296181584425),(319,8178123510204457),(331,5444222898795205134),(337,6239682897714825),(357,7892861565829672),(359,34279874207),(370,6597816280586419758),(372,8177296161661481),(373,2346453878575885483560),(374,32123213479),(375,55939717),(376,8636412626031784),(378,64349417),(380,25012299410),(381,32529542323),(382,32528492178),(383,32529540754),(384,16655125669522),(390,14596634151561),(394,16791486146613),(399,6556959620233269),(400,16792291452981),(405,4041637149800687657),(406,4582072756907572776),(408,15965227896380),(409,5299931857844981254),(411,4620109469126053519),(413,4006599574488698505),(414,19094599729),(415,1126334332071501910554),(416,6486037373407781),(418,10915477798539807),(420,2003299476452429321),(423,2051487104609281724054),(424,41757835),(426,24744125606),(427,6795834684626469429),(428,55407795),(429,4185192348230111782),(440,16042568011849),(441,59091664),(442,28506688165),(443,8175436977693225),(444,7472302259470366),(452,16241731885115),(454,4406370307436085),(455,23395376777),(458,49112234),(459,16448965138058),(463,17548612031647),(474,66942623),(475,12875014419602),(476,4529722125584520842),(477,11758256690334734),(478,4406372997044809),(488,2346778279450777272383),(498,4512129530722882739),(501,4293630721252155439),(505,46170681),(507,3699591431343653),(508,8385296055686671),(509,3699591022661129),(513,15421268400201),(514,7329627454588943),(515,9020485780459145),(522,34426684087),(530,16245742139441),(531,61164077),(532,2003333144297623049),(534,3736207126443148442),(538,33752981709),(539,1968278032948069999754),(540,15421267811913),(541,14595962014340),(542,15695472822345),(543,15696547383940),(544,4582421502334107711),(546,13766487779977),(550,31058927306),(553,2272956331818542517910),(555,7329764893543439),(562,15421648726624),(563,34291150511),(564,619755115073766692423226889),(565,54366889),(568,16034633162377),(576,501541105224551053938727),(577,12113708087344),(581,1922089187256488760452),(582,15970888681608),(585,6768205724679711),(586,4131783713748507305),(590,8812342414243501),(591,14252220426886),(592,16451657373322),(594,2346346144440864768063),(597,1182775522677467684920),(598,7516516383606217261),(599,32538471060),(601,31319215759),(608,17626336157825),(615,3534861210083680886346),(616,2256065247200976952),(617,11759150178277902),(618,2255955631571495455),(620,45152300),(621,16383207118022),(622,14321487285390),(623,16383207117966),(624,16383207115918),(625,16383071587470),(630,12666971695251),(637,31998188233),(638,51207214),(640,11971292707461705),(644,67224269),(647,22591899693),(649,9019454172198971),(652,14312725832201),(654,11970670340647492),(655,605636533943530016765972),(656,199463),(658,29583837332),(659,1894366525462956559),(660,3970782161138690180),(661,8989219225161359),(662,4511792034520653),(664,4042416295539687455),(665,130785),(666,34288006839),(667,7330463097053193),(669,17209454072986),(687,3912760048242185),(690,8390129948653231),(693,15490524221588),(696,29046942856),(697,6415534132065844),(698,27836125838),(699,8812477839940250),(700,2356471823832537466018),(708,1894048285298019877),(715,14315678622244),(723,17626465141407),(725,1705716888382521411653671),(729,32125832847),(730,13449243308651070),(731,31990046371),(738,12393708111573072),(739,108180),(740,30256771280),(741,34418833624),(742,17273598858895),(743,34418831568),(744,64344787),(745,27017160837),(746,17548210693279),(747,7329627454588937),(748,34150121601),(749,4617678786312042543),(750,7017952859361398823),(769,8601641915861045),(775,61710025),(776,12186476694148),(786,11773486374538),(789,10351427526348303),(795,1967304209571269129),(796,34410422441),(797,8213862748890262),(798,4006599298135447178),(800,17487962431158),(810,24755145314344),(811,213845),(826,1071787896534285455880),(827,12885122160547343),(848,34291178707),(849,24753123380773),(854,25168269057070),(855,16309646347919),(857,6838367380127364),(866,9024753373896354),(867,10281332988987913),(896,1182774781673063344681),(903,34289608370),(910,17471689239093),(912,1913118077396995599),(915,125652),(916,8315629300941372),(918,16383207119558),(929,615279180540191235942993558),(935,4477021459104336),(937,55941833),(938,1182883750150548782136),(939,14179598614031),(951,17488499274923),(952,27432149675),(957,34274632863),(958,8951415983895157),(959,605636534120277048601148),(960,13378874284209709),(964,13449243308649582),(965,10281334063778325),(966,1182883607760434658351),(967,17626477227246),(968,34426713334),(969,34426713326),(970,34426711278),(971,34291182830),(983,4042414440107233311),(985,13975692058315273),(988,32936921749),(989,3176526907431739439),(990,203559),(991,27432946341),(992,4583552556868868161),(994,219983),(995,20080191621641),(996,207625),(998,23395376774),(999,204565),(1000,34291182769),(1001,8530935485400226),(1002,4477021452532756),(1004,201509),(1005,11978432910473),(1009,1173624208233972661308),(1011,49114783),(1012,566865534806481813436712090),(1015,64343764),(1016,109251),(1018,213885),(1020,217903),(1024,4582706074240451135),(1025,1097585026463819270525060),(1026,13353360888966),(1027,2292234641039718455),(1028,31730014915),(1029,23381431069204),(1031,23129511976),(1034,17688741645454),(1036,15898807721622),(1037,14179610992262),(1038,213819),(1039,14589767248414),(1040,2254762350482360162346),(1041,2125489689980095513754),(1042,51728549),(1043,13449243309403679),(1044,62223531),(1045,8318658068973723),(1046,208751),(1048,3516412880303743589929),(1049,605581030594700962197040),(1050,4583552556742524959),(1051,6133923488812677),(1055,207685),(1056,208709),(1058,211839),(1059,109243),(1061,16387099433670),(1062,25814925356),(1063,2356327461936969899682),(1064,2309849960703845282948),(1066,16383070510219),(1067,12804953034917),(1068,59061396),(1071,4457805617201508002),(1073,6486178827104311),(1074,13766487773828),(1075,14183638325391),(1076,7083676930625537058),(1077,199535),(1078,208745),(1082,17548612031642),(1083,220001),(1085,215929),(1087,16309915047562),(1088,5660923447027194394),(1091,1059528923904032695668750),(1092,17626476174557),(1096,8174891275718697),(1099,4602273061315110050),(1100,31455797931),(1103,6849983638754591291),(1104,2237698385012348968),(1105,12530075127439),(1106,34279888073),(1107,9024754725782690),(1109,34426711215),(1111,2365586930111887994916),(1113,6903986900071895574),(1114,4582213494395928104),(1115,27425576073),(1116,5372203513187933706),(1117,34418830032),(1119,605636534121101682309176),(1120,8670640303837831),(1121,16792295131189),(1122,4511584128113225),(1123,6903672856501586966),(1125,6777926045398510136),(1130,7261198185168911),(1133,32124522121),(1135,10281332988987908),(1136,34273582761),(1137,32122162831),(1139,8354667072948872),(1140,2051487102957728377993),(1146,30659676804),(1147,17551705083063),(1148,15898943250070),(1149,2345587284600158198324),(1152,2143864869658508988497),(1156,4619017034787758133),(1159,2253823697115934649909),(1160,13378874286306869),(1161,2996169743513440806),(1162,17555203658922),(1163,29039333511),(1164,12805624387215),(1167,13238136261078581),(1168,2310319823034555981),(1169,7930867334583430),(1170,7895060588826689),(1172,2180467588098120782405),(1173,34289870574),(1174,17209721459866),(1175,970295055908645915140),(1177,42759220),(1180,4620001647718856749),(1181,6777820216993808949),(1183,11842745355919),(1184,55674485),(1186,8601229325293621),(1188,25814917679),(1190,4618945975493359624),(1192,66953411),(1193,7330466882428973),(1195,27291900075),(1196,61170341),(1198,28362481289),(1210,64875241),(1212,29711229613),(1214,4583130353959238725),(1215,4406374602403381),(1219,2960444330364965),(1220,12806297311403),(1222,1025706569880248262153),(1223,23129574025),(1224,8318034482592301),(1226,28504549952),(1227,4258728515105497133),(1228,17548210687135),(1232,31317905061),(1234,16039733695110),(1236,16999528353940),(1237,4619857596908850725),(1253,16313948932740),(1260,1728055325344053929098),(1265,2153160793249573589142),(1290,23129311881),(1306,3826100232768490014),(1307,6555167948041780),(1308,28507678796),(1325,22279223282185),(1326,16798207543956),(1327,2346201392622937601567),(1328,58029746),(1329,2292234983697579068),(1330,55935671),(1331,6777926045390630453),(1332,31058927309),(1333,6849983638758520373),(1334,34290130107),(1335,4619862280056640060),(1344,3068292482136298511),(1348,16662251265698),(1349,4293630996130062383),(1351,6204154090638373),(1354,3176526910380592164),(1356,6486041952284717),(1357,8423386415454379),(1377,31455795371),(1378,8601232952322093),(1383,4583551327048089663),(1385,11980299590700),(1386,5851883828957705),(1387,8811237387873924),(1388,8354807203332780),(1389,14591914732078),(1391,31321315493),(1392,17556667198643),(1393,8530935482505890),(1395,15829951401615),(1398,16241463478317),(1401,8989294401258658),(1404,66928278),(1405,30244114476),(1407,59087553),(1409,27416660013),(1410,30254930580),(1411,115329),(1412,2960719208271909),(1413,28507738309),(1414,4618172059567063081),(1415,59091657),(1416,53835285),(1418,6556824222386820),(1419,4477021452532792),(1421,17478134841902),(1424,2292234984099442741),(1428,12113722505224),(1430,54890693),(1431,62496963),(1433,17552512748727),(1435,1967161272925441551),(1436,3825468013987003935),(1439,4295531781450192040),(1441,2310320022336858655),(1443,95907),(1445,9019316742717485),(1446,15418978271790),(1447,4403021346264126598),(1448,2253679091545940451364),(1449,31863181509),(1450,4401502559093938725),(1451,14179607572495),(1453,300141091986769182579518686358),(1463,7471610636593718),(1465,14592988473910),(1466,8949636802314815),(1469,17557083465864),(1471,188269),(1474,23129574037),(1475,13219017613999),(1476,3176524833227033096),(1482,32676090024),(1483,50687664),(1487,17472092684852),(1489,17487963212982),(1490,8952249487262248),(1491,4583551327031819807),(1492,64843797),(1494,10281334062729737),(1495,2310066204542032763051),(1500,542478679135733543054102559),(1503,8952115276639382),(1506,11971014608316948),(1513,16315023723140),(1518,17548074373774),(1521,2051487103507484191878),(1533,50683561),(1538,64843912),(1544,14589766167070),(1546,28495637022),(1549,67207863),(1556,15420864111181),(1557,15421669438041),(1562,8950600209580616),(1564,8390125921067177),(1577,8601228245788780),(1581,115393),(1582,2236207379969595491482),(1583,3320640435233250855),(1584,7858783024910377),(1585,7858231926919209),(1586,4619860081033377833),(1587,8178122433302569),(1588,586198478063903916389377156),(1591,7755433897440902),(1592,4257672150975017525),(1593,32791930933),(1594,29979664045),(1599,61165733),(1604,2996169749554024996),(1605,2346201810574659575327),(1606,4404040383354446901),(1607,15348110280749),(1609,32123213455),(1613,15348108655661),(1614,7860432292323373),(1615,2051487105161051336359),(1616,15691170269833),(1618,16247773284397),(1622,62490254),(1623,12530342776463),(1626,50684073),(1628,4620036832637288493),(1629,16105367754373),(1630,17692731406384),(1631,24206461151824),(1632,53311154),(1633,4401361821875592745),(1634,3752770632618889767),(1635,4041640379614780967),(1636,8319547118802088),(1637,16247771650597),(1638,8811376986659482),(1639,17626460667534),(1640,17626457521806),(1641,31317904009),(1644,9022547363430445),(1645,62236869),(1646,7857544456337449),(1652,9022547631865909),(1653,4620674413555701391),(1656,53565575),(1668,17624997150333),(1674,6486178581737525),(1679,16654588001934),(1680,16035036089990),(1683,12530342776457),(1687,6903987312525075478),(1690,9023990740877365),(1691,6203878968185385),(1697,34274635441),(1700,4295601049061874729),(1703,109252),(1706,4617465059608908327),(1708,2310315555570870810),(1714,1921998196476869644842),(1718,6768202503454263),(1727,49102486),(1730,27836898958),(1741,27836912303),(1742,9023997977327673),(1743,93855),(1745,125671),(1746,7892174370800158),(1747,34279887502),(1748,8811239547181722),(1751,51726893),(1753,125661),(1755,2365478844541708590153),(1762,4257390680574286350),(1770,33603542701),(1771,4186670233060145193),(1773,57750661),(1777,3320921912760099887),(1778,4293912471106777135),(1779,1700312865957124530735),(1790,15970888675464),(1794,26218415263),(1797,4583550499176874559),(1799,23668278926),(1800,31852922925),(1802,1681830089650018995237),(1805,2180937726360179245628),(1806,9019453372170293),(1807,32944525480),(1811,8598479468276289),(1813,8989219225161895),(1815,4042487016464622144),(1816,30115183668),(1817,17626476174523),(1820,13491067975685),(1825,27694546579),(1827,4185544952321740935),(1831,4185541234463371824),(1832,2309849960699147671194),(1837,31998188174),(1839,23799861805),(1842,4602343361617167522),(1848,3912760448536079),(1852,4457592790163484322),(1854,6204153826664493),(1855,4258306301824622637),(1858,32945576108),(1861,3699313055910415),(1863,2003299475244469769),(1867,6505733890464027142),(1884,1921997983236976035849),(1892,2282376769251555482761),(1900,1168540030559038756428938),(1904,17556010027170),(1906,61186757),(1908,4617889892538796553),(1909,188203),(1911,12673878489058825),(1926,4294759441364491396),(1929,1840990801943611913),(1938,12885122293981735),(1942,12803046144542),(1956,14177456166025),(1958,4185333223974271023),(1970,3842321375841801),(1977,48324673),(1989,4402421487757457456),(1990,8317831816976961),(2001,13449243309403695),(2005,7365645602705456),(2008,1144938034923066876855458),(2011,1164148211437266816518),(2012,4620286972878451250),(2014,4440864526978569),(2015,7894105629704243),(2017,2364179410627099641865),(2019,8949633572700730),(2020,23380216818244),(2022,16447756654218),(2023,27292948651),(2024,1959036859198928617502),(2068,8600948797657119),(2070,3465317336850131501),(2072,2069753493177038569512),(2076,4403828865601927213),(2079,6838367111687812),(2081,5378642594998538279),(2089,34274628767),(2093,32528492181),(2094,159),(2095,22280833894933),(2096,6849983639429609013),(2097,17209723298955),(2098,81558),(2099,30115183736),(2100,3718016174550978624),(2101,34279889550),(2103,6768198341918239),(2106,34426707131),(2107,16247378778820),(2108,17271987721866),(2109,31998186126),(2110,27836912270),(2111,3501068108042411657),(2114,13353362459780),(2115,25012299413),(2118,13353363512452),(2119,25146769038),(2120,8847113526539938),(2121,32932193938),(2122,44101672),(2123,22860613667),(2124,13449243308357151),(2125,131297),(2127,32944531635),(2128,34426678959),(2129,8601232952326704),(2130,63530651),(2131,8989020060222626),(2132,32943220915),(2133,8530729728574626),(2136,8354461990884038),(2138,2310106995455191572),(2139,7155734524663464994),(2140,44912805),(2141,109210),(2142,10313425657288744),(2143,27295045803),(2144,27694548623),(2145,203557),(2146,2237698376816675337),(2147,26486067365),(2148,23129574020),(2149,64344755),(2150,15828877659791),(2151,203589),(2152,130719),(2154,29173575334),(2157,95903),(2158,10281058111080964),(2159,199467),(2160,31317905573),(2161,64349421),(2163,64313509),(2164,65631922),(2165,25801583168),(2166,211791),(2167,45174949),(2168,46485669),(2169,115408),(2171,201515),(2173,52242568),(2174,14869220894856),(2176,2364142396675182580260),(2177,15829280312975),(2178,16863704746628),(2180,10383794401466408),(2181,26268053304887),(2183,8354875116201114),(2185,13449243309407287),(2187,81562),(2190,15696548432516),(2191,4439367835568381575),(2193,195413),(2195,16867604926632),(2197,59853357),(2200,13449174320438815),(2201,8670227180917398),(2202,64843924),(2203,17005043355816),(2205,4510861654089348234),(2206,49102478),(2207,17553043578028),(2208,65877140),(2209,6836922120737924),(2210,48053902),(2211,14321487273614),(2212,2310120247737564354731),(2214,115401),(2215,3897946997346339972),(2217,53565093),(2219,13975077886396932),(2220,8812409389685402),(2221,8178677569393288),(2222,32677140652),(2223,4406369501080095),(2225,27425592964),(2229,32931145362),(2231,12709063000365100),(2232,31595798214),(2235,4041355880981877287),(2236,13449243309436014),(2237,34426711227),(2238,34291178679),(2239,27425578628),(2240,54345351),(2242,12875014419605),(2244,4620674144597542050),(2245,16931748933286),(2246,7085755209684102),(2247,3897948512396578948),(2248,2364936015368663884333),(2250,81550),(2251,8390129144138416),(2252,7226149638835332),(2253,2254762353580395565220),(2254,64825480),(2255,29035407495),(2256,16383207118025),(2257,34291155631),(2258,16383072345223),(2259,59093197),(2260,115405),(2261,17211459460762),(2262,2292234982623837237),(2264,6777926182836940856),(2265,2365785162033944954018),(2266,34276210351),(2269,34426681007),(2272,55405747),(2273,16657541588652),(2275,27563746478),(2276,27295046827),(2278,16447085301386),(2280,3500820990655270020),(2281,52766855),(2282,34426713263),(2284,66942642),(2287,605618015212231006646325),(2288,128660),(2291,2310249386641485844),(2293,34274631341),(2295,62217387),(2298,32931145365),(2299,33199580821),(2300,81287159608251111034176343665172),(2301,8952248132759136),(2302,17273598859435),(2303,4042592845553278599),(2304,6147422235541944380),(2305,10351221367918095),(2306,1182775520544470100500),(2308,64345812),(2309,121509),(2310,15828877659787),(2311,4294759446740548746),(2312,15696548432533),(2313,32928516740),(2314,32928516757),(2317,7895884685961824),(2318,17479207285367),(2319,17555582162054),(2320,34290130155),(2321,2310249382204698132),(2322,31871301274),(2323,57767572),(2324,57747603),(2325,59085505),(2326,25145466541),(2327,34426680991),(2328,57753236),(2329,50684033),(2330,16791210354750),(2332,3212766662235806251),(2334,496790094862269765913604),(2335,15969947823752),(2336,8847524773337796),(2337,605636407174237379394619),(2338,53821076),(2339,185125),(2341,970295055909719656964),(2343,27694538374),(2345,8354456611933320),(2346,7887904620439597),(2348,66945712),(2351,7614145052103304),(2352,58029738),(2353,32537422484),(2354,17626460417203),(2355,9023101417381545),(2356,15971561345672),(2357,8989219225161350),(2362,17626471433378),(2363,4620675313902388386),(2364,9024754724996258),(2365,67224277),(2366,31854776485),(2367,16241461853229),(2368,6203733590430247),(2369,2365368574519478876717),(2370,34422512321),(2371,16655125669525),(2372,2365785232539590430896),(2373,32123738283),(2374,8174891812573229),(2375,31326309001),(2376,31455796395),(2377,12393711870976073),(2378,34426713239),(2380,8811378329097375),(2382,10280714513697289),(2385,27690344070),(2387,20218434833935),(2388,12674015933009960),(2389,2003297548416342053),(2391,58531465),(2396,16447352950406),(2397,2346201817042747686455),(2398,10351839440555529),(2399,8139638313653380),(2400,2346201177255962234911),(2401,16036111405223),(2402,15145710468758),(2403,1025597568283200200196),(2404,4583550082975330344),(2405,8952246255810600),(2406,4041145122525855784),(2407,15828877659785),(2408,12529940123279),(2409,7858231926880297),(2410,4041356228758388782),(2412,12814753958238252),(2413,16448428265639),(2414,15418974074944),(2415,25010198699),(2417,15829951401609),(2421,8385998717784711),(2422,16036109831814),(2425,4259643996797229732),(2426,10317281478887464),(2427,15897598187146),(2428,33603536538),(2429,9023447024861229),(2430,7258854982958095),(2431,29963083279),(2434,30115987585),(2438,34290362002),(2439,8949358694810166),(2440,55941320),(2442,17273598334602),(2443,16035440316038),(2444,30106223156),(2445,15421658409025),(2446,30106253377),(2447,34290103983),(2449,26887659145),(2451,7083486392946823),(2452,8317831791017020),(2453,8598475693653052),(2454,13628773830791),(2455,55406740),(2456,23931201683),(2457,31602348200),(2459,4438028557263656598),(2463,31586339460),(2464,6556135953077380),(2466,4403828452479785005),(2467,17472092946996),(2468,8989294794986146),(2469,14665084392072),(2470,7507624615810182),(2471,23129522737),(2472,23395376773),(2474,30249927839),(2475,12805221734031),(2476,125141),(2478,4293948553828589226),(2479,4294019060548591274),(2481,9024747865200287),(2482,605636479971047367547454),(2483,67207855),(2487,104084),(2488,2256065244646371381),(2489,16105367754383),(2490,3898195765886259332),(2493,16383071558791),(2497,4601426637877237402),(2498,523249332865300922278940713),(2499,32927468164),(2500,31048419972),(2501,2256063799249366581),(2502,8177645701632135),(2503,8947705533481502),(2504,27694540431),(2505,34426707127),(2506,31328409797),(2507,32939022533),(2508,27426903684),(2509,16386830994574),(2510,49108116),(2511,53565603),(2512,17488500085946),(2513,53577388),(2515,8811378329097365),(2516,48328355),(2517,66942634),(2519,16311525660298),(2520,2365440418530687476269),(2521,11566109999656),(2522,32936923333),(2523,16042559885449),(2524,4403828864796645421),(2525,4006810749039628455),(2526,4439367835583327367),(2527,32529540757),(2529,27694538377),(2531,15416560737320),(2532,3746602165178009931815),(2535,20081801185813),(2537,27686409353),(2539,10281891470002709),(2541,2273154701721228365991),(2542,67224272),(2544,16040144767620),(2545,16034633436815),(2547,4620001234596689965),(2548,52785287),(2549,8672084219759766),(2558,2069716404444506119199),(2559,4618171372370163753),(2560,27026084502),(2561,4006950936773473429),(2564,8318177032639689),(2565,28479633972),(2567,12185803234954),(2568,27432946308),(2569,17482160576577),(2570,22349963628584),(2573,2165429058339360262),(2574,14254623869373444),(2576,11439874102266884),(2577,14389802766980),(2578,32810306185),(2584,31326310597),(2585,4294759099380866698),(2589,16867600208040),(2590,31998186697)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33212,get4 s33212 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33212 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9e14e533938c51331ddfa72b83b677849b79c9995e26da646281a7a526dda922438517148851676d490f7f99dee0e89b15061d0a612c801206185ae96f92ae1e88de624390a69cc809201e808a26d8a1a91f8ba526de1f6271490f16b99e286d8f99061c4b204981862ec882f8dda62a3c941879cc807a02284b296f8bb28ce9c65032d2ae48c813206180ca03489b66bf81911e8cdde597882e80da0167548cc679e8cd624385ba16d85ae01fa73e6789a4277f8c6a14387a26fa81122669ce24c68d560be83826c991367ec807a87ba11a1bd844e2b99fe91e8c5b667885ae805a0364648f9a6cf827a2d387367fa8b863c387a1243de7a3358dde8059a0267f8e5213685a216a99e23ff9dfe41b9bea2669ce24c683826c99fb201e810a23a890e0919d922aa506f13685466c99fea0e180ae3c38ea13ffc5aa9768ffb8508bb1394ce5216f83e63fe4e53377a01616c8e523feddfe1439699394c96631fa59e6fa81a66c94cc720b9d52377a01680d812612ca732678807a6c98cc616e85ae41b833e96f92ae77f8cca06183867389be9331db26377a0163fe85360699be920bcdde331882e3ff85ba16d85ae01f91ba3c999e201f8e5232c8c620db87f204790ce3e68156a1e827a02290932bf82a5394e862475894e42489f261f8e5261d4fff3318d0b3c98bb120bcdde04984b29cc99e201e882e16e85ae41ba5be4aba0ea0618c623ff911e3429bee0699b293ffddf66a881a66e54d0b14885266f6418740d818626d8aa26bf482f9cc809201e84b201f8cc63778ffa136853614c85aa3c9882e3428d0e9948ffe43e894e751a0066c69bde266931943ee01a0019d4a3c383865684ffb0bb8dde597833e2f0a4f22ec4cc73778b1e3318cc28d08cba32c8ffa43e82ea9cf85b6168969a86087f31fc9e0276d851a6e550fb3fe965e5798bb216d85ae01f99e24648c620db91de4464ffb2c98b1e2c28b0233d84b23fe4cc743e8bce2f7a73e16c8cc543ecb1e37790fa3b48ece44c91da16d85ae01f919246e89be45451db3b48ece44c8dde597a6922c791da168807e46e915226d8a9e3ca51db3b48ece44c8b1e59785be5a6814a050916245489b626f8a7a227a6468a751638069e72146850e6f8896677d50fb43e91611fcd1da1fc850e6fb51df476850e1259d55476de7e1499ba1475dd461259e6d46ede721259d49458cb1e3778bb216e85b616b807e3189162678836e446919226f911e454d85245451936788b1e2c0a49e047818626d8aa2962516301f889a31f90ce446911e45489ee34389ea617515342489f2277986d447e01a1499be1446dcae1259db543eccf643cc33e430c5ae2ec50bb22f9d15429e13602a507761a985d3b9c0b6a0d4dab940a835348c3866b7466f78d85067bd40ab209801202a8ee6348866e02a8daa0044f073d5988136ad07636a9f022ec8d7a5a68f823c19e364299bb21449ef5429d1c69e19dc60e89add36acdaa7bf8bb235e81ba6b781ae9e19bb141dd07673d8bb23e08d7a078a5b69179dc6064838a6ec9f0206b8daa7bf4d2302a801234888263b9cd7e2ec4d232098d213b0cf365234e533cd9879348c66e00480aa421a60a3488e523b99f0e3b081528734ec335e8d229828e527c0969a3c190a67b88e9a42d81663b09bb142dd8966048f5662250a70f48ec23dd4ee77c09f063a38ee641ed8ae0b49839394cd7a66a99ae41e8e5241d812694582863b4814a054a51204f8b2a0a881062b7a33e8a74d23982907a3485093611984a3d3984d421cbb200445e39c39976178507b0b982ee39450773948cf270d502f40b837e0e59d4d40bdcae0eb9df93ffddf62539df106cc1b26e5837e6df4ffb04982ee11ea7463f44f879a7929216294e5364c3228638bbe2f0a0ee36442bf8a182bd3c1c4ba9454c5f8a182c1284d54a0b2936919bc0aa004866e3178d7e209815201f8a1215e9699317c66e00488262848bb119bc82600480aa19b8c5e3c18d7e84d857f15f96993c1cd7a35fa2a63c183d69e184de84d96993c1c67a3b0cd7a0108d7e0b990ce0c5a4e935ce19e01c44df35c9ba21379b95317c8263174d731399501345da1297f9905317c01228ce1362ec49434968e4d19bc01202a882619b443f28c843d19be136394812633ca60a2ec8b7a35f8d7a945a5e65a689423b48286496857e35c8e4e19b457f345857e3174d171608f0519bcdfa2eca5123948cf235fa516979969a35e8106109866e66785863454d730bb8d2332fa4e920bcd7234840ab3b080aa37a98fe101882d3b0c0aa004a1363b04f833178f075528c5e5548f4e5534ec337a8c360b98ebb2eca60a93a4ea331a9f6d3a2c08e054a19139ac132325c18a325a23d38bca8a2c58f1d38acf4252c4c4b04c8c49389c24620b4e0761a97e135ccf823d58f4a6214d2360098063ce97f9347de0677c8a367104d174ca91aa6fc4ca73339ce1325c0ca0624c6358d96c296a96bd317c5965638f565664be73ce9569) (ReplayFast.packedGroup 6 0x36e969a0ca840e9e1920614481663a690b50cac012054807e46e814606e8d09029c0da02a800636e823236b8012054807e05180a616a8f960f391b646e850a34288c238183293e5c0aa02985aa0018dba08c80124218d7a5a68c3277d9e721419fe1381cd7a30ccc3227c89de42d988e3d4980d30cd11e5f689e25f8432b41d8e05029c006036815202a85be35f9085001c0da054801202a80a628390123798cba33085be00182ee08ecd8a2ec4007036815202a80a62838de633085be4ac89f6004807e05191ba06e80069e99151029c012036815201f81462d7894602a8c323798976029837a16a823a0f383de0f88d0a0ca8bb22de8e2e09b432b142810e14788be52d907e4458ca232a8c5a0ca423b02a80a616a80da051814e054823a3e5a67e11d4f970048ec3145969908ec0aa02985aa0368c3237989fe010801205481460538b5e3e5a78603c8ec20bb847696fa10a01690862f08bd22f88a2e2de82393e5c0aa02985aa0de80da30c8de625d8012054807e051894634280620619085018c50a446810e1478c6622f8061029c0da30c8de625d8012054807e053894602a85be13690a614c853e432a1924a49206142810e521806a02988be52d907242090d63e580ee0ee9d567548cce17250a7036815230c814e429a6468caa1924584cc733191da7eb83827535163036815202a85be1368de625d801201f81462518f822ec8f0a20b850a446810e14791da319838a0929d567549c723338d52833913a326a2ad429d0a6036511f4928f5a3d4985d429c15230c814e429a19211350a73e0801130cc012036815201f81462d780aa37792b230c841616a8d0a5a68bb22de8e2e09b81ba4584d0b63698d631e948530cc0123428c324298bb1430d1ba0699205429e26e3ca4d0b03680aa37780122d789922c78d093b9dd561259e7d001c0aa4ac8dde00480da054807e0519b2a001948614d9b1620b9a5a6c28f0e266981a6268f566244c234479df526dc0ce927410f475a001036d0a6036810e0dbc5ba16da1dd058c1627ff88c26c6416322d88ba6c8410f03690a6131808e308801203690a6131810e08c816216a836d144d8be778436f0238156047969a1449309058c0da87890a5036c012429810e03685ae16d85ba678a57216d807e36e823246e85ae16e8dae058920e26d8d7a433836e4308ee526dc07e26d91b9483c07e01e8156047915147bc9ea27b95613b9d11a142851e481836e3b949b726d89ee564a59a565416301f8232446850a11391da0e2807a0919cd275081561a885060478b86318920605893cd036c012429810e08c80da16c807e36e91ba16a8bb235e90ce454c1ae481451f3008c0e754450b483a0250dbd11a481850a0699abd036cf821478bb235f8d6e0db80da96d8e7e46d8d7a36b8dba3c88b164bb91ee45452ef8049d4a0ee9b1d147cdba2ec8d7a35f8dae147a7863e082325a69e9a4bb838a77d81ae6e5451f36b844e3e045131449b961419ba1144c51e1449db5521da7e6c984966af460f4c59d1a1839c2d4c5c60a18e9c594c2dbda77b850a79a52ef7349cae1429b7d476d1da33151bb46ea0154b2c19e06b80054a4de6a75084967fa51db0e7838a74949b755f957a3cd9575043c10e42984c602389b616ea19143ed4fa430d4f63d394fd26dc10e02390a61318156047a73242984c600489b616f83ce3b0c7f25a649b742987a3131808e16aa1911addd566df852a75045cf02f9009113cec21ad436783a99d50d1d25a39542bb0d9836a00da5ed061e0ea8fe8f25043c01242987a237981860ae84da16885aa16b807e9d1a73e67890c23c2a7268dd90fa481923284b911a26d80b601ea846055810a011810e22a91da475920e30088323199d167559cd23338d5244e91363dea16e87b834637f844e173860274652339c9914e0dc50fb01f853e15189b73e090fa26d911b4469dfd483dd4e1259e75476e0267549d1677f511385da2393b0d0fa26dc38a0e89a7d0aec18600490a626d82ba4764b4f3ab93d5243c2ca4d642bb16e87a237999e29cfa74601f8b4e4818ec29c983661fc82ba243807aa118d0d42ac2a689a9111343da9e394a4f1243d9e29c9836683a807e9e3890e34382ae4ef4d0f3c9890e2c08b263b282ae0a9a50e4f293d634387113b0d9e231887f20d9836e6cf8c8e057816642a8a065218ec252250ab28689c642a8afe2c89bb605552074779be92d3c5ba6788f9a6cf995e2d38516318507761a90763cf9861476c9b606180125a691da481a03679e851a6fa5207061801242989b6476969a16f87f20f8913201f819e477db7e1259ba1476cbb2678811e3e6815609e808a01e82a62c0a33a3c7519330383ba97a8f8d44cdabe6ca851a69650fb7539b220e19df9145d0fa1459e021419e7d43ede6a7fb850e77b49b742985b216d81860048bb25a689b61fc906f38b8b7a9c98f2a29fa77526dd0a616d80122ec969a16c8f8205081861e889b63794fff9918a06)) (q (ReplayFast.packedGroup 6 0x1088d3234b90cd108cec206c8d7a35f815a0018d9e86092a235b8cda8c4415b06c80063658da2165851e3b08d7e8f78d7a36784de10894f653c89e27bf9be28049d4a4a99df60568c0e1178f5a36a442300181b23688ec235fa3de137867a001859606c8d9636886fe1084f7727589ee6034f4b1308a6d3d1c1de17c4f0f8049b1e22f9ff93b0c0062eca50a06c4e274b992d23ce92dd381c48679b41b300181b2381a0ea41444b712d995a0bba4f1381c98206c800633990f132ac02a17c4a6f049916d273e6ce8f74597905800506cc00690581b115fd7e2273980d06cc1b22098ec206c855d145e10a88741b306c85aa16e8ec106cc1b2145855e06c857e16b851714590f9132c14613241b315f8596045855e3898a6e06c95f21c741b300185961478dc232a81b22414a6f31885823814597001857e3718dd216b85b61139bae1458b864938c6201e965e93a8f2a34b8a7e2a799e2858810915fc59629b969a15f8e077719e361439f0932adefe6629df5147d02e771a5027c0411714781167714a6f1578597165800613385bd1fcc9ee54f45971658f821688006371854611345971fc969a1fc80063718dd229b9b966e89bee6df9be26f98c6a3358c0e0e28caa1658f0a5d24597354913a165829a3274cab381954929bc0063748dc61fc8a6e3c38caa780a02a75580b63038596a0d4cab1fc8caa77d9d4a79ca01202d8cd6303a8363d18ea132ac99a32a95826c2a0f655c89ea5584cab2668f4a3d689f2356913a0a68f7a32aa54e77e4f0f1fc954a3819df67529e7280480b6303a8363d0a01a3358ea1381c9ee278953e72d954129bc0063718dd206b9bad1bbc0c209186f609597c5071c1c654543cb1bb9f027b883ca6b742b30ac9cf66b783ba7c0443f10f8a6e6b74d930f6890a02090c9140c5026964d23321a41a8e64d171498cce3a84d0f6fa848e6e84d0b3009dde334a2dd0bfc2fe594467b2ec8d7e5a642ff19e82fd341c8bea0a94b5308cd8e9239ddd2f9c1ba805445f13ca21211747ef095824631d44df1378f751ade5969648f4e3cd9595173cf0e1488ea114acb06415451f0458d2273d4513867a0bd0cad8025fe8f4e5ff410f0e19b31036ca3672040cb46da72669340ab7979fb21259d25029c0a64899de1029c0a60e195aa74940a769f83826c140630339035001c0da02a815200185ba0188a0e029810e032a1c28638de646d8919043c0a6036806228380aa00185ae16e81460548b5e00485da11d92ae96f927e2f08be2a04a0ea3918c62345826e681990214a99dd032c0a6036806228380aa00185ae16e8012054807e05191ba0438de646d91c6032410f03680622838012054807e46e80a602a800616b85ba0518cb2259a59e032d2060698d09029c0da02a800616e8152053a192036806228380aa00185ae004815201f81462d780a67e684764aba5be0328de62f08be2a04899283a8e4623f8c623458d0a30881a6640826d029c0aa00480da051815201f800616e85ae0188a0e40491ba04380a64548fb692285ce0928b863319209029c0da0548146004807e02a800616b8d0a0188a0e029410f03680622838012054807e02a800616b81462d78dae27d810e34288fe9e189921fc8b1e3c98c61043c0da0188a0e0048152029807d018c0aa00185ba036814e054a19203680aa00185ba01885ae054832a043a5be0aea38e1a38821043c152051801201f814e16e90ca16b8d0a0438dba47190c1043c50a14785ae16e894637989fe25d89b6043920652d88be41c907e435912a1fb83ba7549d561ad9d421448d0617247ef53a816655745137549cd23348d110cac0da0548146004807e05380aa00185ba01890ca16b8d0a3778966430a66611d406302a800616e80da0538152864832a02a800616b85ba00480da054807e051806236b8dba08c8d7a14291ba2f9844e34288c255889e255740630ca80aa00185ae16e8012036815201f8146053a0ea96f851227f8dde25d8042018810a00f8d0d144c15201f814646e81ba342a646144432b02a800616b85ba036814e0548b5e0ca8d9202a832a08c8dba36b800616b85ba00480da054807e05191ba14287ee2f9e64645447ef01f844e34288c25588be6559432b02a800616e80da053815286480aa036800616b85ba004815201f81462d7832a3798976018a6461fba5be913824a20847ef1fc8c61018c94634280623818c7a659993267a87ee67e4e07658992e67999f61fbc8be1fb432b16b85ba054807e0538b5e377832a99185124aba5be264908e9f0451345491b90cac15201f81460538b5e34280a611d92ae96fa0f20328cca26482869f0925a65999ba68299f27389905029c1ba46e4063251844e0188d09001c012036815201f814602a800636e8232029854246d85be0f391ba3428bb235e81a626d9205029c0a603680aa0018dba36b8012054832a2ec8d7e16f83f60fe9bf90cac0da05480aa001908635f85be35e8232004807e36b850a) (ReplayFast.packedGroup 6 0x12c814a13084ba2098f3238184ee3bfd4a238ad87a06598ad381cf5e4dd44ef4238e4e094824a38aa58638184ee8514e2b4238e4e07f825209282423cc82868c281ea5a386be631912269b8f625df8dd6369805a3bf99821cca8663aca64e38a93ce5298eab3e1941138acf0e3aa978e38a96b93aae3f66158eaa8f396713c3d6c25e598b290d8f413bfc252090a38282da806385a77a04f49571bd89563b0c452930872a6ea8ed6268e0b6913495786d86f626886be3b08152423977a5e68b365b98efa31ca43a2554efb3bfa4b13b0c9a23b08efa3b086be0b294b24238e6e52a8152526982a51f8b32255c9ee2554ec38ec8ec23cca2f639ca0b63c388253b0ced21bf9c560b293d64df94aa0cc908e40f8ec2393881678b4f431ee9985268c9a23b6c2863c38eda8c24f0f4bca44d3bfc2863b487363b6c4620cf49a32688f0a1bf86be42381523b6865a3bf8f425494eff3cea22646790f69d98ac23c34edb1af8eda3bf8f433ce8b3a39896de25589ee0b2940d3b6cf3a1af8f423b68f8739386be38a87be160982a7c84f4339b8f3a2ce8ac23d095b68d8895645689ee422904e4f24f4338a87be58b96424fc49a31af908e2684f0f39994ce4659509268c15292c89a29874efb0b28c85268c9a20b294ad268cefa39989a227b82ca5204eff0b294153b6c2ca4f44ec3393833216082ca60a9dcd3aec2161f09a5e4134e2b08591664134e07693a70936ad7963cd9791365c5fa4614d238f78991341d4024bf941d33ac6d24654c879c78f4e38a4c7331c8f4e31c8f3a5e74c735e88f425e64c339a3973d2fdd3b21db4bdb34ca5e52cfdb3a7ef43530d4854e732442306684228294b132cf8ce92bcc3e203246ef1bf86ed19dc3ea19d4ac70e28b112adc086a1141c73cd81c50c9cf360c94a3f18b931528ec4823e149e7300a55124eceda24e49b71538d21018c54a018498314f89b5035ca9a035492726296a520acbf6702481f40785ba426480f27292011edc5264c64183547952905ac18201081691ecceda8d540070019f111ebcf3200146b72d78aed1abc9e25fc45171e185151a7c2761a746a33d888291a7c7ae440467b8479a3d165cb4616545d30e29ab5165c8462ad8e3e9008a3915fcac60f443f35ba83f1155c2c660a45438a1a0c9145c7b61ec93c10b7c2de60f44e74daa58254b43f30fca5765db44cf610a0de515443351287b65ea43f324983f1108d92689e43f36b694090f7c2c651943d33ad8e621ab92750ddcb4640343272ae8e322d08a3d0b7d45a0659805071cb4238c8aba45f41b32ae8efd056cc0e0c98f8d004c012001c15a06c81c614f80060b78da20f780060718da20b781b2056853e03385b22eca7260dd8bbe3238dd2368853e26d90968b88d390b7c1b200181c6056853e0338da237485ba16da2066578bbe2f48c8e34e8e5a064818e08d86a1071c15a06c80ce07191c60b783d26908ffe37d43d30b7815a06c81c603382ea209a55e4aea6462b78bb285091562a997c50b7c15a06c81c647182de41b89810b7c82605681b207191c6365800607184d205681b220980ce0ba95ce9768bbe2f682b23629749071c1c605681b203382ea31ca49e2eca60a35ea726453837508fc02a022991908ec1623c341c706c815a0ba800615581c60fc83ea207807a0478df625f8bb2982815634c8d89071c15a06c855615282ea001882607183ee0f48bb29828f2a3628a7e2a78c3e30e8d32247807e946842215f911e3a397e5071c1b2056855620982ea00181c610c8c2a370965e08e41c705682ea0018c423ae41b3056823e0b781b20f891b607183df41b8bb1071c2de056823e06c83e260d9a4d06cc15a0b7823e071a59e3219a4e001a72606c41c708f83de203969a071a3de00143df0b7823e0018d9e203969a2ec8d7a8f7810630c9efe79c84e66f842df08f815a00182de1338516371906e1ad8dd213483dd145c4ce0b7823e001843e8f784d237081c636a41b306c8c610f9cbbe34143df4bb81ba06b9a590b7c23e05682ea001837a0bf83e60f784ce65685b237485ba5a68bb20b78b7a38ba3de44c9bca3a689e6678851644c891a16588be44797e5133c2fe36880050b7dbe66c881a6804423f0b7815a08f854265682ea00184ce16a8bb248ca4f234b99e10b7c5ae08fc2de136815a0018af220984d23e082b238185d2030807a4328ade2ec867a8508df65f1867694a823e2c990a91a6c69a1a745d317499a92bcc2de136815a001880e9828bb219e8df68dd99a20bf83d60fa90522bc807e94695323a6a0cd2bccd3234a82ea93b8af1203c15a20382fd381d9fa66b83ae64c4423381a51a22f8421145cc3e02491ea1458d39365e7262ec42df0018d966568dc2371815a10f82de1594e071179add36ac2b243e4d072f48d39279c9462628d06165e0066f7851a79b457f7c396aa75644df15f89e627497d9117dabe1219a7d108dd463819ef906ce3de071415b00181b23b08d7e35e815a))) (q (q (ReplayFast.packedGroup 6 0x597901220e8d9a2094a634ce8a6247949b312a9d11235cdd2368965d20ec04220d883a83b8da2425485b01089fe360965d207d06a49c9e521269f5d1ffc8021eb479b1ff9eed1e5c4ba1ca474b1d293be5a0879e59e474b1d28796645474b50e879a508407f216881e01f874a6cf88d657ba1b658089b259548d7868885b1d282ca207874a4eb88d64e3885a4e489b34bf89b1216d3ae235938e399881e1b2874a26ca6e227b89f22788859235c74a0b4909a01f86a24ed481f01f95e21d282ca868938909de3a643c407f207909a09d90821d2807e82e94ca42382ca4e39392885919a4698fea43b88d64e78ea641d9399235e6b2388874a01f8b364e294d626c427709d909a207c2d21d247ab47c904509dd0a61ea9b3e207939a4eb82764388cae6cf874a1bd82262b7826207a978a4e242776cf874a01f997e27b89e24e793a21bd9b3609d47ab2cc90de42288d601f8e021ea8b3243990f6437908a2358e6e01f89b27d193865fd901e33a93ad1eae1b61ea4e0341389b12ccc07e1d2997e1ea881e1d282ca27b89e286d885b0a193a246b939a46c885a4e748d71ea874a86d8e011eac74a1ea82ca82e93911ead0aa39b874a2ac8b3201f87aa92189e21d282ca235a0ba4e848d71d28b322ac8e6e01f87aa92189ee0b2a21646790f620790b6235807e574923e58950b782e939d235c74a2cc8ab239b807e1eaa48606b82ca88591a23fc89f634f9b36235a0ba407852e4e150ab1d282ca82e938d380c2ca4e3481f429a0ba4eba0ba1d28b3201f8ab227c8b8a207938e43990f648f9389207e0ba1d2807e27c87ce5cb881e4e28e024eb50a70b2874b42a874a62d90991d2c2c61d2508708a816a8ca474b1d2a0ba4eb474b42a89b24218b422ae874a0f482c682e93891d2c74a0a190b642a8ada42c82c68d382064eda2fe8ca474b42a89b24218e3242d807e57d8ada8d3874aa099602280a24644f474b26c90862d08aba0f495ca26c87861d290a542dca6642ad0b6426a0ba42a50b742da0ba4ea50b742d95fa01f95d659189b28af95ea5329082488917a422a1321a8964d42dd0b657aa1b64ea908e42095d626c90c259150f305384c942dd0b65cb85ae569a1b64ea908e420807e26c964606596322d7a44e89f81ea59387c63ea50c301f81961b29632588a44542dd09a86d90ab0b193a9429c9b2531908742095f622a8ad7082960a2b5508342090a6421963a2d4827a0a9921a48581d1420d09a420908658e963e01f819657f9471429c2c64e950870b2908382e93a541dc9f294989b141cc4a61239e767a08e96797506b49c848a1299ec5415e7ce4159da61269ced415c49212a9ec540fc20a918502f6d88386788500f4039ca61469b71403c5261439b7538ac10a87d4d871269b752ced5da049a5be11ea62a361a2f928fcb3a4d746335cc8e2a4fd460768a8a3e18c86067094ec31879ed53afcada26a90091cdc2861cd4ebb052a07d397e6de40a4e2b0659715341d1f65c74c87403a175232cec25cd45b72f688c904bc5b604b4bdb0b298292cecb3a1b786c65054b3b4f686d24fe412f04b881913bc4ee5cc86c65e34a5f461a10e19045ef03ea7190a5e1220a5805a1cc85ee62e49ab03c922d178c5e2979467f29a91c684746577669fd20ec9b6113bc6de19542779f48f9a83e412f82e812e09d86fe4df82ca62d959109dc6f61bf82750a2cbc20c58bd909dc12e13b98b609d935e4de93764d892fe4d942770b295225639772543412f04b827652a98b60b298ad09dc67e04b828a52c827632198b6528427739884ee50d8ec61bd8276054941a2b0947e1ea8b369b2428b16da46604b828919fc5b692c428b0b2827762d815240f42736bd81aa699412f38a85b613b815291986f604b8ebe1af98b609c978e5279f7e5cc82763ae875226a867e62c8e5e5ae8f62455427362da4b209c93f6504828a5294273065906a5c596865dd412f2e0812e3d387ae1d48a5d04bc6f61af8b3a34182ca50593fa52b947a1d489ee6ac812e09ca1765254d072e08f620b290564fe4b3b2ce8ebe2b082ca92c8d06398a3be4f693ea51ba6c9403c20a177902d38ad8b638a86f613b815241c900e0b2940541cd7ca50b81965ef500f40386be41c89ee0b2a71650c50730b29425415c752004503f528819661e502f8e9a109403c2ca4f74f97843a45217c4f870b2943532accaa58a4f5f1eba0313d0c2ca4d74a5f0b293f90a2c7aa0a28a5e5904ec35cc8f365ce4dab36a978d1c2df227c3870a7b74c633b08c627749f853bee4c20a182a61bda3093b6ce623cda3cd13bd8b613b4ec33189a9a0df9ab53aadbba69583ba6de4c636bd9dd27444957853a2f513be1b61bd8ec21bd84ee2d789561bf8c623818e2b16da465318c95613b94c21708efa3188eda2094c632d686be3cc881631893ce5298eaa5284c632d78b5a318906a1f18e2a3ae978e58b97853c3dc2a72a4c635ae8c629fe44ef1bd89560a186fe054a44e050a30a) (ReplayFast.packedGroup 6 0x120a1c144bd8d201f512b63a807d447c48294551171209925440c48293e50fb120a42943cc4828e150ef1209145176c48217650eb120a18d431c48285f50c3120a0f112ec4ba01f44c7131807d130c4c201f414b052807d12fc4be01f44af12b807d12cc4b201f445b116807d118c46201f4457115807d0c7c4820c74323120832116fc48216f446f120846d34acd2a01f45b316c807d168c5a201f4d3734d807d34ec48234e447b120847911dc48211d43170c5807d34ccd3201f426f120826d166c59a01f4453114807d380ce0209850bf1eb9fbd42dc74e0044eb71eb9e852d0c472157448712384867faa416750479f2d08e3e1e78eb68fc50ab0b2974d132c14e13250a700590a6122848664b50a766a8492648509f2838919426e4fe4149cf9422dfb23a5a025420c49a78e507742090767d3508312284a67ad404f0139082126a0727279ee1420de4e78c8e9679150771269e452eeca422ee506b7149c7e01f849e8779c31417d3f65ce87c25b8504f1eba03d411c2a29d350438059d4a1289efd09dcf6204ba0ea8da8d6211d403300c82751eac0321ea4ebf00c8ebd321c0323214ebb00c8eb90a5c0320a5417300c817105ec03205e495700c8955407c032427435300c8351132c032132477300c87710afc0320af4c5f00c8c5d404c03273c4d8b00c8d89402c0327d84d6700c8d65400c03244b4fa700c8fa53f8c03293a4fd300c90bd3f3c0325714f3f00ca31d3a9c0329aa4e9f00c969d380c03256b4dab00ca0fd245c0322454d0700ca36533ac0328554c7300c8fd121bc03221b41d300c81d130cc0329a44c0700ca69908bc03208b4bfb00ca3312fbc0328a74bcb00c90092edc0324114b9700ca14d2dac0325794b3300ca109298c0328484a2700c8bf9016c03201649fb1229041013df4e0139ee90ecda72729839a733438312a83b26c383826ab43b30ec8386779494b2529d8e1249eb5252c4aa1269cdd195c65625283b60ee9b11252e20274f43a72529d4e0e99f01252c94a12784aa7d3494b76384a674148cb1229a71216c49a78f48135248196627480f31c8da91cfc12e87747177569da21299d0d1b1d6a273d46b31b186de5d9451714594be516465f1d9875a554465b59f865918fc146053854300c8541003c6b2003460f4008949169cc3223241fb01b81f90d1cbc22f883450dde0ba01485a647282ca0dd460b0bb82f20a190e9054c15201f45a70b48375141c2261ae43770bb82f20dd85a6141927a4cf82c6478873e18292aa4a5871a4cd460b39f82ea0bc82361ae45a701492d2141ca660ddc376141857384d8de2879437701492d24d185a64d1850615c927a01492d20dd933e1d78f3e3ad8812417908a2da9335169c79e1e4878647892963f392a9141c5064d1933e01492d249e82ee0bc860a4c085a61e1872a4aa460b0b982ee055805214192d24d1933e3cf8d3601f86073db9695169e35a4cd45070bb82e60558b522b68b923728b95135c60618343771b693350d8c75e0dd415713595da01f4053014a136014885a0558bf20b98bce0bc88163929185014c12e01f81560bb82f21ca89fa0b987ae203805218287162899d1a1258dce1c4405300c82ee0bc872a2fc8bea0b9805200b804a0ba8bce14185a648e8a62205863e0d8928e19790c5298c7ae0bb82ea2ed8055203c12e01f81560bb82f21ca89fa1eb82e6203969527ec7661d392b5203c2ee0b9812e01f95da2f38bea34e897e4a9898a0bc872a0558bf236fa1c66398c06092880d235cb864cf485b04b807e2fa82ee0b98bce56c95d9169c5060bb82f21ca812e01f82e60ba85a647f82fa7509cae19c928e1bda751141c2ee0bc872a04b807e0b982ea7e09e567769d1a141885a0be923a16991fd1c5c60a055812e01f874e0bb82f21ca82e61c5863e205a136015460b055812e01f874e0bb82e60bc9e56734860a7978816289a1361eb485b0b982f291c41574a1926604b807e055923615e82ee0b982ea1d5843a76d9cd278d85ba47e83320e092621bd9e5d055c12e01f82ee0b9802e01285ae576815625f95fe4a9927a27889f249b9b3649a4143050807d211dbaa01f483f2d4a46120ee3d601f48372c0a48120ac0320bba3a115de50680c40571eb9ff5010cd065d040333f8804200c8a0a8794033010883e00ca60a015857620a92e24b692ce4b08e3246292be452a87a3db8d3e15d805600ca60a2fb8bca391804220da08a20ea09a3a78a064be483b27b805520ac2d2015457721689fa054807e15e804227f90124a088d5015c03220a8b5e4ce80564b5804220d8152216a0ee01f89fa15d88d520ac03298293264ce80564b58bee2f28e46010883620f8a624c1882a27e8586235883a2cc8f6e45292a24bd8de22119f352ccc04220da08a25388468268a064bd48d700ca60a2fb8bca3918b322359f692cccf6e37292a120ec0329828bee2f28e4682b9f5a3db8de24a8404f3a59f5900cc12e00c804e055804227f8b5e)) (q (ReplayFast.packedGroup 6 0x10812e09d81b282e86320ae908216e831a20580aa13b82ca28f463309d804204b85ae055847365a83190aec93a2b993de1ee96d109dc04204b81b209d91da18c86fe42b847216282ba82e812646d922e46285ae8d1a4fe56790aa2f6841e1c293dd09dc04206c812e09d85ae049869e00a82862fd427701086321bf812e0c6804204b847216282ba82e81b293f812609d905e4238bda3939f5a7c384aa1c5447301086321bfa0ba11c42bb01086321bfa0ba0ae84733d0950d0aec0420ae8d9a94242bb01086321bf812e4408ce62688dce36f8dca0ae8472448824a04b8a6e263a44d0aec04204b858a18c86fe06c83760ae90ee27392ca3aa49cf09280c201e8bfa29b49a3273804118cc04218c85ae06c869e1a8c07a02282591a7c33e2f8812e46da7328e38b5e26846332068041169e4aa5bb44ef13b950d06cdb3e01098b62c497325cd81b2010812e1a894ca169973a5c986322d78bb624ea2621f1919a3ea903a07a869e91396ed2edc5ae5cb4b130b281b301081b24fda45606c93f60108f6a4f9a4f62ed935e03a93fa32681b24fda3524fa89ea4fc982a2c441b301086f63cd80423988bb64d7812e1a894ca025882250093f2a058dda3788dce4ff93fa48f8e4e06c9d967619da2756839e06b849a7309b8e46c9ce906cc3b606c84aa8274f370108e622ed812e1a894ca025882250093f237393fe4fe923e3939fd607184aa74e4e635cb80412edc04216e972d010c0422ed96fa8d48e612edcf363f1804220f8bb65c04fc73cc80424f882ca06597053cdc0422eda1365c047cf905881d010c7ce2ed80413b7e0ba4ff4bb72e08e61010c0422ed4e6382e9c61010ce628d4832620f960e0104e632998bb782ea631254c7621d196f124ec93a0b1966262d895259a4ad70a9808a45349530b2893b82e93b924ac2ea4be448712284850a2c5b20a2490316c892906ccf3606c423f023823d20be52205546670e786651f9ce1a3b747d30ba92bd1e7cd2a24e479b2d6903d1dec6968fb45975a38bb515fc2f23848a2502ec48e02e45570e589010f7cd7e20b432784d855620f82860c98f328d48b820f78196398a1e68a690b29888a0a07a85961b6a40a526945e2d1857d165d3e64ff93f21de93ed0f7c2c620f93fa0c9883e52a83de22a8f328d4875e165a62252545570c98f323c287ce8d4a1e68a68dd62828dca378a62220f879a1f483f239385561e79ff11f4c6fa7b9479b1f9a62258587ce1e687027b9479b2b68556393879a3938b722e0879e80ba03a7c3a00a68389521fa993e781839684a81963988fc651a479f0b19e591e6c79a7ee43278d487d23cca1e68a68de220f8e4e0c982c651f432758594720c981ea71343270c9947a1e797191f4d61e2b543df8a6883e0f743273ea83261f48ed920fc83e0dd81d14c0d71269d4eaf7a49bf12d3ceae2d352ff03d807a0164eaf3aba5f9037c0de01652fb9c892bd4bdc8b62309ac61249a8102ac0aa4bd9cce12a9e614bdc4921269d313b7c7263b752f34bc992265184a664b52f34bc849e12a99bd4bcd9fe12899a9005d32200599fe125992d4bbc6421a5862920ac0be20a523345b923290752e74b99f414b6d2ee4bc92da69d52f312884a669f52ef6bb9a8e1279b254b9c4aa74052e354e89ea54f52db12a9add4b5cc2a34e52cf155932912fd1ae12f52c325f898a7ca5173335811245c52bf04780ce01652af10784754aac4024804f4786191bd08dc2363d141f3090825207c52a32e59c654a5cb6a3cb528f14587494a1dcee71186527b452830818bca4608f3d49fcb7e94c527b6a78e4d1aece7e1ae5277762a09a1949c9949ccd325ad8fcd49bcb96536526b98d944a0b2981d499c1726c2495f082895d498cf525e3524f8878c3e34e524b0dd863d2f6ce229ac8bd948fce229ac982948ecc0231983a2328523733c8479420d2364209f1e1229e8d420c4a642052377fa9e6a1239ef5465d196829523333c84752d0c7ae686411b30281191e7c75e1e744831208b4148bc482561506b12090691e5c4828ae407f1e5807d2cec4822ce4ebb3ae807d178c5e201f42970a5807d0a2c28a01f492b24a807d489e45a01f4097120809504bc12e01f43e712083e5486c4828bf4bf71208bf5108c48210849b712089b5061c482061521712099e129bc48229b520f120994120bc48220b42bb12082b9482c4827e74c7b1208c791dcc4821dc493b24e807d43fc48243f5207664807d480c4824c751ff12095bd47ec48254d51f7120a1cd47cc4825d751e71209341478c48250a51db1209311475c4828a451b7120a5bd46cc48249f51af120a75d42bc48242b4fcf3f3807d469c4825c250cf12090cd357c48235750a312090a1468c48274245471208545467c48276c5197120a6c5462c48298a517f120a3f911cc48211c517b120a6ad45bc4824ab5167120a73d458c482909515b120a27d454c482728514f120a2c5452c4829c15147120a68144fc4826695133) (ReplayFast.packedGroup 6 0x692a0aa706a09631c899a32c90aa1b091bb1d89781344d0563448a6e46ccef246c9b6a70681a682551b312a9d8a6e481a66a64ef38089bf60699b31344da9e0a1894620d873284f8c1680fa0228119bf67828cce73887029ff4c1746c84aa76a9d7a7629cc66e49dae3338c1631a899a3bc8d565bf8d1146cdda682b91a31928041220c4b616885aa0c7905614e8f2616ba1362938de63b89a9e010870239386b27ef88824a250bb46891a612a9b6a7069e2a82890ba8204ee325d8ee1469e03e3d7a00e7829eca6cc51a37669d7a7319a9a7b29da5293dd6e01584aa81744b716b85aa1c084b5228c8a299649bb0baa57e31c46d71d187624ad44b71b58da23718dce16885ae16a831e12d8a4e42f89ba2eca0ea010919b1d69039293cdd2373a7b926ede661249d3d12dc5a216a831e3748da237385ae136853614c84b63398d3a8d4898a2ec9fc67f39bd677a9fd22939d3d220c9ba12a888274f518f7ae83ba6b542f712a84920bd846e0ee9ad118cc3a218c48833bb87de220517f0b182d24dd515f1eb9d4a3789d5d1fcc5ae16a954a27889f21fc95426cd95393b9c2fa19747933b987c11e3ced21c98f6e2ec90551b5c5ae16a86b201046c31e4878e52389e252946b31ac86d61b686c254946b31ac954e1b29519443d40a0b2976142bdd9a73183a26a650ab71789f283447f31fc9549141c5061c0509b3d494a1425c54615b508364483ba0e29aa119edcba76383a26a342c316e983908dc2c219e8235417e0261fda0013c9c1263c9a0ea462503f2f1a4c5287c6fe287503b1d9a059135c4d668a4fc77be9ade7c087f67714fab20b8cdb33c8cda0554f872d3875e46a4f6b04786a20968f3b02f805939bcb1a2d8d1822cc47bf2d88e6e1ef8f3a463a22509ac4c672f826a13183f62be8b1a46982a502ecc0231980b9101c4066d784062888b8f054809d2a3cf6a6914a730508059101cb8e2a18a8e29c8f86041a802101891d3e1c08e0b98a8629c831a9ba814203d8bc93dac4a66724e9765499562ca4e934578e9276b8e9a7654e933a58e927664d8701481da208d18601048171eba04918fc12e459865a2088816361808a074a7321e58dd29ee863e1ca86f643c463f004812e18f80413cdda8a1249acd361c82216ba3de9ce812e1e5827690591a218ac04217f8629208c376208808a905812e4538826074803d1bbd30212786ed208c822339a41604b879634e8c3a3cd8d853d0d95212799c93cdc822414812e1e594c25cb90f204b4eab8bb9791361c2a685288cb18a8041208c12e90582761e58042468862a17e9b3e00f88251bbc8ca69d465b06088210dbce828c58c91060c0a6206403f029803e2064053190804100fc12e029836e36f8f6a00f8052010818218fc7661d383e73e197cd060c12e94690a664782b294086ee060403f029803e014e4c21ca87369138e1a5cba0b500fc0a604b836e37292a63668f623da803e1bf812e1bd805213283e619681c273e403f04b92a6008803600e803e485898a1bfa12a06b86f6245910e27c8ae50ecc14e3cd436f05580a73d885ba82e8de20ec863e0db85ae205812e373839a28f916a361811e1c7a81e02949bf2c9a17639343b318f83b216b968e93087369138b1e0748eaa37889bd3cdc14601649bf36d89bd3aac11e36d8de2907463f16b812e46da1b604b812616b83b237892310ecc36e16b88163738de204b863e3aa82ee45b91b60cf8bc21a883b24238b5e24e887e3484eab04b8e633618a3d18fc63e4334d8706b838118fc192860863d2f6c0521324bb79f48bc92e1e32a18f921901ac8be52d806aa104b3f6d69b221269acd2c4cbc289549bb02a89ba14e84aa7ed49bb02a853a74d417f227817e26e4ae755882ca4db49a34628b29037ca8e2a18a2e037469f7ea9fca12a9d290ecc6a29cc439b1a792910e0db8a47784aa26840a702a80a60e089ce0ec839a1269cb928fd1ba28f849a12a9cd928fdeae1249d81273da721269a8d268cd866e2494b03084c924ee7d213247cf25fa1e51f0debe80d8492767450b9a2849a12a9ce911bc94a14242bb6de819e69d41b32cf9b3a7eb8e8e7ee405f45b917e017846d010c1b262d804109dc04600a960506cc2ba09d872a06c8e1a1cd41b30ae82761ca81b282da73918cc49a72944ef1f39695121c0926a742bb13ba41613b8276010812e0ae863279a805612199790aee0ba06c80420ae85ae1f0996a82e827606c82ba01085ae159811e15780ce062812e13b801e57390960f947c301081b282e82ba16b84ee09d812e3678d7e36092a656789e24fb96da1f0972118cc4ee09d804204b893a73e85ba373804209d812e24e9cfa16b863124ec4861279cd518cc4ee09d81b2010812e24e857a4268dd236886321249e967a289a276e8b8666349a3693995e6b081a66e946337359d66146850e6e0995e72c44ef09da0ba06c804204b86320ae908216e831a13b80561a7c69e1268492758469f73584aa7a344ef)))) (q (q (q (ReplayFast.packedGroup 6 0x8a6a62239385aa16ba13636c85722b68b522dc82a60978b1a1518676991869615a874a45a8516164870904cc1328d4a29a988857220f8ada2dc8e4e16a85a215d824a91a85af010a3528a6a62220fa1363cc8a662e0932a6088326a098e3a06598a915dca8a010a3528a6a6228798a0a84d8db215c883e2d48b720a9a33a19d82827a4857516acb52089822209082a60a18b323e5808e23245a33938aaa4b39a2504ce3528a6a6228798a0a84d8db215c883e2b68b722a88a9e2a188a601085760648c9604c855d15dce4e15a85765ab8b4e3e18e367fc457739392ce6ff456f2d48b72055829e04f87e62ca45472b68b522dc824a01e8e6e0a944d75eb82ca50844b70f5a5c5121d0424b984a61279d81083cb5a008820e06c42fb9ac9a9e321a7690b3c17a2ba41b363782a5007c7a2007416305c9e19037c08e48640c71f0879212684aa739401f03780c60078dce1688de228f8db616a856e06e8ac9037c5a2031801e3788dce14f8e61007c01e85080de06c8dd23688dc6031857216885ae16a804205889462628bb224685760b398ca6cc9d5e811a00e808806604642cf1d9875a197983a32697e9058c042058801e85080de15c85a216b82762ec8d3a1e5841e69a85fe852a449058c01e85080de06c8dd23688dc6031857216885ae16a8bce2ff8d2e30e8c3e2ec921615d804269a82ce058868e04786722f2865e4a192766cc88d281142cf2468656484865e5378ae1007c0de16b85aa00741b303785ae16a81b2007c01e2f18c3a22041b316a85a2151a28a03782ce371857216b80420be8c3a83381b23b98e910bec48601083760a785aa16885468a280de08982ce371857216b87aa83384b606c8e921d3875a0be952d12dc20a393448703782260b3807a16883760148c3a0db8e12121921609d8b321eaa125121cc3a263898a2928e450dbc4d601042cf16a85a215180de36880c615c85ae092863285080420588bb270e41631a3856d037c57203185a241585ae3fe8631031c57216885ae14e853603180de0588dda3778f262ec91b1058c0de031812614c853614e857216885ae136863205882ce3798ee22ec90b90b3c12615c8c1618c416314e8c169c940df14e85a218c822637180c614c8536037914e12182ee04985a214e853614c80c63718dce3c9863208980de4858bca0108dd215c85ae16a99b624682ce30e8bb249d836e2b8865e058436f0be90ad0b3cce634e85a1037d0520a181260bb8d2e05385960378e8240c8c921c98a928ac40c714c853a16885aa1ec82ce371905234b898a0a184b61659a9e031836d0b3ccc60b38d9608985a216a853214e87b23449a9e031a66e39d8a962a2a1aa1aa88fe14d9b0a2d7807a0bb857216b826224e81ea0a7a77e01087261d690a23798f321fc86de42a869d1fcc5ae16a87f1331e0ba15c85ae83342cf36585a216a853214e87b23449a9e03188fe82e857216b8cc63a5954e4de82ce56340c70898b5e0bb824a09584ca0a980420318b1a2c382862aa922e90492ed1fcd5461fca16a5524e97365822699b8e7e3449a9e23f857216b8f6e39381b1365cd126a788fe394801d344c63214e88fe3b88de60498572305c5a216b8f6e2339a8646248ff16885aa14c853a1ec853615c85ae1368dda3778f2630588fe70fa849305cb5e2519a9e26490c66608bb284f80423059d5e811a0226fda03e78282fa3294ae355889ee5564acb14d8546273d48627384aa1249ad127ad57e27a9569293c7de1eb4a3318088c918cc7a218c48831c087b51ecca6e425463318c801e2f187b21edcd8636580411ecc01e311927919ecb4265484aa69143a380b9b2e0e89e0519cc57642090ae124918d18cc5ae5c3460b1eb91a511ac042107870229743730bb846a49b431f06b8a3d007c63236d85a2378a1e619c860a459831e2e5801e2c98fa10c7c5a2485916682e85aa2f48ece0dc8fa22a7a2e2951856e0498a6e2f2a339007c63236d85a2378a1e619c860a459867a485a0ba37685aa0c784b616b922e2e58a3e3e88b1e2da889a951838215b801e1ec87b606994851edc07a0428ade44489111ece1e61b0876340e804119ec2861ec926d182c632378a1e619c8db612d876218286791d8c3762d786321688de2879867216a84b616b876224d8ece48a8fa22a2914a0a793511d8c632378a1e619c84b61d8803a132476316885aa0c7922e0058b96051814e2de8de2376805a08887621ed88822b79005220c14e21f8ad22b847b701692fe4608ad221f476320d8fa11d1d0aa1b0c7461d897c227897cd19ecaca49b467318c85ae3db463316b867228c83763f842f70bd867a18c89cd19cc5a212d85aa0c7905614e8f2614c85360bb85ae136a13682e8a4e0fc828611a88823778d12024914e47a9b0a25a867280f8b42808a0467579bf67829a22333899a31c9ce21eda7fe1fb9b3119cc3f241582ee1b084aa76a9d8a7319b926558e962668c721e38cb274890aa19c91b91b0c3f2) (ReplayFast.packedGroup 6 0x12811e04a8e8e3ba83825b1959a057816652a98960b3810a61980ea273443b05580a684d42f708f8156029905616e846e1eb87221428e8e3ba934e56682f62d7894a10e84aa0e2849276f443b05585ba566801e5b180a641587ae1d2849a10e9cba5f5915a1de474b05585ba566801e5b1874a729877b05580a6415839e0cc80aa1bd880d1d2c15616e959a00796c60298af2729839e0cc80aa1bd97990bdc9ce05580a641587ae0bd819e06e838228f89fe26042f70bd846d1c8c23e055801e581807a273819e0e0a0ba9a8423f00f874a08c8de600791b604990c20cf8be2196877a2328722010823e25e82a508fe7321bd823d1dee1d21dbc6f682d474b37aa6ce447474300e802a2fe82751cbcb062c68286017462b1808be211e400f049847a2f888ca003862a25e82751c5c8be7ae470b6678b6683a46df01e811e3ce46c7030a62d13ec51a112899a7758d590abc4fa0ab87ea4f046bb33c89551acc6b25b595061b497051a7c976024914d1a5c14230181b1187cdd23739175006dd7200646174a787564b745a300f8f6d0b7d0c6268406b65292f231e403f04b80a600f861601a812629b861e65292f231e881a2d7812e0928bda91382dd0e9c0f22f642431d98041060c082458406b185803e029861e049812e1688182482869646290c233d8b262c092f265292da07a89be9138ad6053825209081fe2f2894602881b606e848625d9cfe1a78a6226e8c760e9912201a469f3758c511a5c12e00f80a618792f26528616168812e874904648b867310788c9187c61e060464f63b84a66354637037863302f84c9189de421269efd185c0a620680a600f861e05545d71229ad107cc1c27c1404f01381f241c89fa42241f381c84a61229ec100fc63e49281f2905803d07cc6168f784da029881a905905204982ee18f897e25b898a25185d6022a3b28748b162c28ed621a972e13281fe245824a090825205f8e8636f804207c81b606e8fc63c392c21fd9f3d187c08e287812d185c63e263a44e41446132d78d21183c0ce3e645d790585a316880a617585a2384a14a6d982a5175d72e8fa45bf41487268ac45a3168863e2d785a218385be18f82f2029812e262897e18490528f7812688b8726185a2b26d48b7a64d993a5cb84ca0a9814e20697f600ea0b609289165ca98ce2b989de1754617029972e8e04613183a22e00f460f04b85aa09e803d16acb262c38b1a2c185a916fc5a21f3863d16ac722475457715da771168cf6202985a206081561f985aa04b80a615d81562d782a229b80424b681b61b184aa1949c49168cf6216845af3b4918916ac12e652815600385aa91345a304b80a69dc85a2060400f431800e48b45a302981561f9812e1bf85aa41a85a201045ab4bc994a022829e0a8824a42892da06e8485168c64e1949d5115dc71612a84a27c345730209c2115bc47e1cba441156ccd215545473dd97f9145c5f617c8eca385803a011a43e3cb40630188425139c40e09644e31dea339133cb963cb44333cba2fa57043a36d28f5a426439308b86b90b7c0be030855a48d8569096c01e16f41f307c9a7e6a5861e69e41f307c9b021929af907cc6161899b2d04cc13218d86127b641333b09ee101fe1368798a668a6a35215c8dca282a62207a807e04c81f20108e4e16ba2a6461856e6769a0e18b994d07ccada2d48b720a9a65e89a825a1a88b6104cc57284da1e637281ea01f8ada2d48b721a881320a9a65e89a8b62096413315ca1368798dca8d4a29a9888a0a20f8e4e16b81f27c3813281c81aa6cb81423ab41f315ca1368798dca07a807e7b985ae8d4a29a9888e4e1a89616282883e2b681f27c89f367d69e4e7e8849a0ab81426ef9e923cf41f3879857284d8dca07a807e7b98db216ba3528a6a62239384e201086a22828dd620f8ada07c81423cf8ebe2f29e92222a5d63e194e670483966e741f348684a662941eb0b982ee055413316ba3528a6a622393857206d9f0d01fe3528a6a6228798a0a84d8db215c883e0108e4e16b81ea0a190b208181fe0928132064807e6cb8f866984133119a6be1db407f04c85ae8d4a29a9888e4e01096168798a0a84d8dca375857220f8a66183843222f9f52827a02e1298132879a136375a3528a6a62239385ae299883e1838a0a585804210c88be15c9f521fa81928148dca07a828642c81fe09282de2d48b720508bca0e88ed607c8a62314807e0c585fa1a39e1e0e4936910cc1927008f8680241f307c88a10e8e2762ca42df2c5958a68d98f268b884622f860d07ac13216ba3528a6a622393857214581ea09282de67181b663c42df879883e29983f21be85ae8d4a29a9888e4e01086be282a1363758f322b68b722e0993e15182de13384e610c8eda0e887525ec45472dca1e6282a29a20f8a660fc8ada64f86fa16ba3529888e4e010a13636c85720c98546064855e39a86967e387821c285924e045470bf856a1d08749145e1e620f813229983f21bea352)) (q (ReplayFast.packedGroup 6 0x4784c658184b6251905d08ac0860fe80ed042c10a0de80ee021410b0de80867c1810a6c983c60f7a02612e9205042c0860dea17208a9fb2095837a0919f060428d3e67f9a0279e82d6809839677f856647442d708a9fb20929c7e095837a021808e091a70e80e810a6fa99fe6808c3644c87ee112a76e4f18fe680088aa35c422b0219f06042837a34f83c20ef838e8099b2677f847a31f8566967410b021810a6c9837a08a80ee7c1422b0de83c663fa025042c0860de80ee7c1811e0b986de04282d6809410b0de808208680be0428ade67f9a020f083967ec9dfe5f1822a1a6888e7a442d763f808503bc57e038c25a131408775480e202180ee0b89b2602f837a67f9a024d2a0260e283b60b59dfd0b8c3ba0ea838616e40ef03b82e203881ea7c181b66c986de08a871d0b8c51a03b81567c181ea0389d52136854a1149dfe7fa87ea06d9b261b7822a8849f061fa81b66c98c6a04b82e20d083067ec800214f936a106a02685ea1b914fc2ca1e9807e5eb451b03880ee0559f0607a81da139c0be1328a6d076c1b66c940ef03b81da6c980860389d5214f851a12c8fae79e8bba77f898237884e514fcde2413a35228290cd03bdd5213681da6c980e214f9dfe95e8fca3ec808614d851a12d8fda4168fd63e49e7a3359fea03ba03e1728dde80940ef80080ae0198dda80988be03b44b725d809248641db03884b607644e7282904d12ddd52038824a71f806e15f84e602184b622a890a8098c0e316925d12dc40e99140870389d528058be66c980be16d85fa07c857e092840e12d84e671fa02601b8c0e316a1ba3f090da32888aa22d810a021a00107cc1f280545fb75485fa7c181560eb837e80988e277f45fb0de9d5209284b6809838a77f82ea14f995e1a38da912dc25612d8dda80f45bb7c1a0262599dfd16dc0e22f99b26076dfb20109d52638863a0dd9c7e07686dd146cf8e0c2a026772a0010b5c6767ec40e303884427c140e315f80e28058de201f904d038c2d66fa84b279e844a3fb905a1468cd60389b262668cee809801e35586c631a9dfd0b5c0e26c9857e6fa825a0b5837a0f8a01677f9ce23328cd679e801e0cf42d70389b266fa9d520b58dde09684e6809837a0f89fb23038c5a77fa54e3f2a1ee16d8a6e09d9e7a2ad8cd645ca0021c1883201d90d29638dfe17f98e116dc37a6fa9dfe7ec807a754814625da00201da58e4a2863a638837671f81da8b5805a86a89a9038c0e26fa819e6c9457f02998b6413450b8d4904d12dcf322e787ad11ed13212e443b30b857d10bd26e11e44179ee904d0f7c3c60eaa02644c9d510c8c08212d83d62ef83210c7cda23738f1d0bdca2a42982ee3398a25009d0fa009991e42983de0bd831d0f7ccde33890450c7d0fa00990a66478c3a34e896e4118e0e0dd8a250bdcbd687140273398c3a10b922e0a7812600942cf293928d074d1ee2b889f255c41af2ec8605031cd0e6ec40ab4479055011cc662d58ca1009c77215f8731003c026031800e02a801e00a8b5e01191b64568f6d011c00e02a8de20078a3e011812b06e81ae273a7860e0404700380aa36d8de228f802a2d78146009801e2dd8932396a41e29e8a9e09e80160a981ba27384e60dd928100ac0aa00aa73248683820038de20c7402b02a800e378801e01e802a46d804628f402b00980aa02288ca00380c61e38f6e09d802902ac00e031802605585760498f6e02a812a0748b5a2d7842258180920b341d300980c615d80aa913812b07a81d102ac156049802600380c63db85ae4bc994a07a90c62ce9046232874218a400f031802602a8156049812a00383de2ec400f04a80aa05581260f7800d08fc08a581400f02a815604992f2652823e1f982f64319236411800e37c42f702a857607a80c600982f6074c1d2833908e16d42f70a1909202a81561c9828604992f2652857603180264118b2a4968b5e581809282e82cf833926a38c9c4e96e412b02a815604992f2652802646d916e4478c7a11d90c24118dea09d8a6e014812a9998ade87e42c303c805904ac2861be8bf502ac01e02a91b60a18126009825a031812a19ea5f631e82765818bf61be86a108fda6a010412b00780aa08c80c600981862ec40ab00980c641587ae1428eea02a89ce06e8a3e377846e3a3907902ac25a139841602a846e1fe8e9a0b040c7009807d012c12609b402b9868fa1009c03e2098026049801e46d833e4308be2196804a00a808a23286f617e404b9cca1d22d7876e913402704a815610e8dde0298a3e41587ae1428eea01288d6009404b055812a3778a3e01e804706e89cd009c12a055801e3778dae029843a41587ae1428eea00996060118b8601283828d28b4d012e86624c8191011c12a055801e3778dae029843a41587ae1428eea00980371329605009c0c628f815600d8026011804a047a62e786838226696b2403852614684aa76f412b08f815611b801e02985ba415843a1eb82f614280360098046) (ReplayFast.packedGroup 6 0x35f812616ba2fa0078b7a15a92563cb8a7e2a98e7a5f1a5c648580da17a8ded036d99a0a7a33900dcd7e007815604985ae4bc800e0088f2e4ba8dee35f812616b8f2e2a98a7e495a2fa968801e2de8e4a2f084820a1a3b2666a3ea29b825d008c02235f801e055812600d854a036800e16b8f2e4ba815607a84e610940db007815607a8d7e11684520368cbe30c84cd036c01e055854a04981ea109807a1b780be4708b321458111000cd520008f4644e40b706a9dc502ce0466fd9e0a018c0b634540370088d7e007856a0d3815607a80362bf8b1e2c88cfa3cb8b9632f8dee258813e24f82a500dc02235f801e15a834e055812607a8b7a00d8f2e2a290460188846003908e39340630088d7e00781ea05581265ee856a0d380363cb8e72018800e4678e49018c02235f8f2e2a9801e055812607a814a0168b3210c81e500dcb022c98bca0a940232998b7a008803607a815604980ee04b80b23ea8ed2018814a054828604f925a31780da88e887632f817a36c8ade04185ee2fb417b1eb8179036c03607a815604980b23ea80220188a6603b812e052828631787ae036817b0019ff60ab9bf5036c03602c8faa3b4802203b81ea05580622de815204f8286496814a0498da63948db235b829603c843d018cd620188da632f895502cc02200d8156036806237b817a29980ee04981ea0de8f0a011814a0548a1a22a81da07b88f607c82da02c8c1a3338c5a279910644290d63ec8d5294e850107cdcf67c0815a6b741ef22a804607b9cf67be9f020c2a48e27941ef06a81ee6df40639e1806107bdbe66f79bf2955914238f930d076c37a80a9f0a75581da9e180fa23d9bee016a006361830a0fa8fae7808a4231541db7c284266ca892a0689bed036c17a299803603b815607a80220de8b7a0118cc230c81da054813ea1881ee681a01a755a042801904625380da58441ef3308a6600d80ee054a862008815604f81ea30c812e0de8b7a01181ee07c9ffa7c684dd07cccc2054a86207c837a253830a80799ee3ee90463e79c761948a3607e41f3752894e75141ef33381ee756992e7518c12411a5b270b851244941ef3068d1a449a18646f830a71c99e641141db1eb8dd67728a1a757a046803894607b418349b847d05ec02200d815603b815204f81262de841e11f8ed20a1894103bc1560498b7a003916e03b847500dc5b2003817a16c80220de8a661eb8f0a011905636d8de2376879228f846e3338c02316803627388c227991064358d52353899a0e0898244686921489e6900dc046333837a0f8a7860e09ce2446402329987ae35e8036835802216c800e459827605e90560e08de2786807a28f81a6273417b2de81260cf916e03bd0c21cb8345008c0368359b4e35e81ea055812603b817a0848ed2536a0ea29f8a9e39e8e72270902a9cd8a263758afe660842682da4d6008803a294a2d68cd417b35e817903bc156049a0d635e807a29b80ee05ec47e9cd8a9e15b40ef07a8d7a084879e03b841a37a81822f1817a82d94da9138a9e2bf902905ec28605e41833b48d7a133417b0b0811300e810b2f2a66103bc79e3b4821235e8902133403735e811e00d85b207a80ee042819a3ed410b084811216c810a10941133b48a55042c79e3b48d7a32f84cd03bc03616c81560478d7a8e480ee1c7860ea198426375836503bc03616c81569b9a3922e68d7a8be8be216c81ea2de814a09e817a4968a2e904904617d88c900dc11e35e89960de8a661eb8f0a01180ee45e879205590563338de23768a3e11b8c5a353913a0a689e623089ce01e80be0dd803503bc11e35e8ed2108a6a258182861ad408713d8ea1011c04680d80ee0218db241340870219f06110808607a8ea603b804680d89ae0219f060479e9207640ef02181f1038c3f60384087011a03636e8db61054047011a016021822a06e9b25021df0621280470119b2603b81b67c1404703b9f061108d3e021804604b80820b9811e037810a27d85427a4410b0e9a645011c08603b9f06042818279e84ea07d9dfe31a82d610284028099fb2011965a8008c0a0448bba3fd910601082b61b68c9d044c0860b98636044404703b80860b5840a80981f677f81127c1818279e84ea335810a22a88f601142d707d9dfe04480be03b9f060609e7a13a8cd6021808204283364d288aa23da026011e0023028046155894603741f702182e603b818204486de02f80827c1810a67f9a020f590ca19d8ade08688e67ec97c62aa86a67fa872a1c487e254b411303b818279e80860209f060429bea04482d677f83d64328d9222a88f6809a002302a552441a1be47881f50b5dbea7c19e7a335810a0218d3e0cb8c6a90185623908fda28e913e43684028099fb20ce91f680e418302184ba02180ee7c1913e8098c5a0b584020f59fb277f818280e833a4418a420d09fe9060c18202142d7480808503bc08603ba2a6378850903bde7a02180ee021808e08a9b260ff83ce77f850e0679bea))) (q (q (ReplayFast.packedGroup 6 0x1d86823169ef222f862e92540b75a5802626d99b202c863e3409f3a7d599ca7449f66309807619d8c5a6bd83ba22f8ca24428fb2197830d014c49e6a681a26e440275a580b20148dc20098a6e109402702c9696339804200999720d28d3a2f190f1014c0b25a581263398042009823e65ca4ce02d85da37d83ee10e805102dd69602c80b63398d3902dca6e92940b334d99725a5905225b99b226380b634b8d260bb897e02c40b734d969666ca35202d808616a85bd02ce4ce02c40b73d08b4102cc28631c40ab8c89f49021c042440802769a802670e406300d806222e9ad61229af5018df3a1229ea500ddf4a1229eb1008cb6a3db400b19b9dc5000ca660118f0a008810e000800a3d882fe3768db6378825a07b825a07680366ca9a5a6c784fa0ab403709683ba3e38fc243680366fb9be223089e500dc036069a01900dc25a3e38fae4358cce3168d520598d4d002ca66004400300d802200080c202aa57201840030028002043802229987ae3c29e0a72b9b963d8808677183ae77e8dd622b40871eb9e0a36d8de209680b1002c00204380360088a661eb8f0a002808636d8de206180aa6e580b37809df613e84b276d40ab693a59e39f8c8e3e88b16599824e2b48fde05840871eb80ca782400b00080360088a661eb80867829a4e00281e220b408700d807a000810e008818201880b66e54063693800a29a882d000c10e00d8f0a011813e02a80ee01e80b2060819a000806206a9f09000dbee6ec8cce31a808613d8001060ca6600d80ee04b815604981ea043802235e8faa36c828631781520609bb26f89bda1faa061060d1aa0b1935a059937102cca6602a8036055812607a832e04380221eb8f0a01180066fd80b213c8faa53d8286317890d02ac32e043803629987ae3c2804606081f26fd80b280c80aa319823259b8eb507cc18204380360088a661eb8f0a0118db637881860768c6606681f26fb84b259b9e7d07cc0626f884b26e8850e53d89f22b1419b6df8062755413f29987ae04f81820668db629987ae060819a04380360088f0a0618de2076838a07bd15e6df9d5613e82b5076dbe680aa01213e84b279d419b4d59d5d060c10e00d802229987ae3c28dda3778dae8119bf6808818613e822904fca660568182369815a2998182375803603b832e0438f0a011819a73d87d67c29efe306813e251894e9479ef9066c37e2029b7d060c7ae6aa8005056e5027c0837e753410f00d8022299815a076832e07b810e055811e0608115043ca6600d815a07681ee00887ae3c28046061810e9e18996066832e757a0469ff838a07d824a80c913a722a1869eb8f16812a19670e410f0cb844e376810e75741ef0cb87ae35e81ee36d8dae757838a3d741db05680360088a661eb81da35e91c67828db607be78604541db056803600881da055811e06081169f182b1076c15a00d802229987ae07e819b3788dda07b8212113415b00d802229987ae06681da06181f207e8de237681ee0849cae7809df677e9aa22308159084d95e88189822268b1e8be41fb41b9e09061c25a3d8818641541f3076819a29987ae3c2804607c81fa2728de2377915e8119b323d78cce3638c6e3eb8fc225190d643681f621c923907ec1f2076819a29987ae3c280460a58dda07e821233380a23a8850e0a682b712c9cd10a6ccce3a8850e0a682af12c9abd0a6ccce3a8850e3638c6e3eb90d607d89d612c9e710a5e0466cc9f7a08ac4b27a1421307c81da06680363c2804692784b226581fa07d913a44d8f7a87ba08679c9cd279d8c226af41fb755a01a80a8c226ca41f733381f507cc03607be0ba1c741db06680360088a661eb804635e8db636b8dba4719d5e02a8f5e8089e0a3089299066c0360668d7a3ea876a064419b00d815607b811e29980ee00887ae3c2804606081da06681923e6899602881f27c281b66ca41f33338c6a0218d4e6b78f6644e419b066811e055803611f81f28be802203b812e11a41f731a8d4d07cced22e641ef0478a6600d815600887ae07c81ee060c1ea3ffa7869918dee3078cba06041f335e91c69e19e0a7719aa236c844507bc1ee6578c4a19f8b9a8be41ef77181b66a841db3c29d5e73d9a7e02b80867558db22eb4087333808505ec1ea37c8dea33a8a19058c8ca1a3805100dc01e05581122c9802207a80368a0845204b812605e8eca2f28356058417b0228eca04ba77e0e4816326f888104fccce31a8d1a5bf8d51044cd7e8be801e0558036114812e04981ea0088b7a054814a05e8dee07b82fa044813e4118162016a3a6a1d972a28c416335fa2fa0be827e998a13e076411335f816209f81fe0a98afe8a3a34204441ef28a8ba2220417b35f8d4200d801e0548d7e8be815604b81ea0088b7a0be8e4e05e8a0604f9046076c702014417b35fa2fa00d812e008801e0528152055845a07aa82205e8c5213340db0368e5d05ed72a220411399196f5036c89e38a40370078156008800e4bc8036) (ReplayFast.packedGroup 6 0x27811e01f824a2f2825205698fe034891e8ff43ef01f806e09684c600085a10ebc3ee99541c30708905056c15a0eb44ab7ff8a3680b44a36b79efa06e9efe2838dd608f88be7c043c37c081aa6f9439f0f0839e77144877eb9ee20e59de1120c2a62f28126050825a055440b22f9ef90edd17e10243af7bf81ba6b7415b07081b66c7406f120811e3738dbe36684d20eb81c206e9cf666a99ae7c09ade01e80be9918ade01b83b60569ee20ba82465f191d2359a31a1a6406f99188aa02f807a7c08c0e7c28c5a0478ca24428fb20dd8bca132806e71243af120811e3738dca36f8d9a1349d4a7bfa01a80483ae06d8c0e6c7807a02fa64622aa5524428fb20dd8bca1329c7601bd60601ba1b9120cdce372847f11f81c206a9be111fc9067bf43af3728dbe11f83ae070a01111fc4d23728b2d11edefe7c088b67be42830a0808e0a1914511cdb2a80188be80a446b6a89df222f9df9117defa2169f3108ec91a08e823d10cc43210b895104cc1327bb444f22f823d112d94a05592f245444470a9a3a62e98b31110c88e08f443b2d6820a2b4a33e06c43130058d35020c0829c48311038e6ba32a403f00f80e1021c03e021402300f802106bc03e06b443300f876110bc03e466442300f86b1105c03e141440b00f8a11101c03e13543fb00f88810fcc03e49a43ef00f83f10cac03e0ca43e700f8a390f8c03e3e043df00f86f10f2c03e2ec43c700f96990efc03e4ca43ab00fa1d50e9c03e4b1439b00f95490e4c03e472438f00f92d1096c03e096438700f97690dfc03e510436700f97f90d5c03e511434b00f980d0d1c03e607434300f98150cec03e60c433700f98390cbc03e555432700f97b10c8c03e5eb431f00f96910c2c03e514430700f944d0b3c03e502429f00f944905dc03e4f0413b00f945504ac03e516412300f982d044c03e5ed40fb00f9761017d3021bb845d00cceba4048aa9005c98a0129b5e0558016048897602480fa003827e0a1829e08192362f48dee00ca7c221ba24d012db5e00f805e8d48f6e262801e01780168d4803e2c98b222c38b1a2c1927e012828641582ce0e640fb262803e0b982ee017a35203e8f6e415405f005805e26282e6000828605d405f01780162c9811230f8d262e5831d044c11204a8d7a00f801625d805e0078b262c88b1a2c1a35249f81920a19b5e28f80020e086c246a412b04480160488976017801e2c98b222c68b0649fa41e6d7812a28f4113017801e0058b0e1cb405f005811201790ea262815625d813a3588dee9998856904800d04ecb262c38b1a2c191f204e8d7e8cb411326281e9017c0162c98b222c38b1a2c183063498d6233f98720c2805e6d7809225d848600f8b268d481121d1827e49943070c18d2e3138c46003430b0a180150c1c01604e898a6d7815504ecb262c38b1a2c191f204e8d7e10b417700f86d618540176d7898a00389860058a460a94017262800e0058c463838e5503ec03e1ff8e25005c03e262896a25d80922618a760c18a8628b8a220c292f200582ee049800e096805a05d80fa92f430b28884061ba4307262896a2619b522ca803e6d7994a00780422df81920c1875a46a990e12a98f90c1db5e652800e007993266581264ab42e32d686950b6c7ae53742d700f825a12b42c3246823d0adc10608f429b24ca34208f4297050854108fc23e01f829508fc03e01f823e82e82ca50f416f8caa302918816e2f242970b4823f00f97e282e82c6518414b0528a7101fc03e01f423334081d5084df027b883ca0e783b6771832273d415b0569dc60eb9cad081d22e05541fb1a39a6907dde2222f9e1507cc03e15189ee1ab419b00f97aa1d4982505cc03e1c0413f00fa0cd04be0ea1aea0a5046c03e96e40a708181fe05081729bd8bc9009c02603b403f00f80a604f812e9b3a3de00381264ab812d029c65a3be98b602940ef04680ee0669d5d03bc0ee9d8411b00180ee7d7407701d811907bd05697d867a076c12631e413f04f873d074ca8e2d041836739a221299a49058c1262c4847504fc6fe19640a704b813e05887ae029818200f9d5e5a58006414819b1288045060c12e11c80a7029813e04b8012058c5a61d9874e5f3413f00f813e04b8182058418746d9055060c756004416304f812e0b2a0ba4f78766004413f04fa0ba0f9413f00f82ca3b790b604b410f04385d66bb410f12684a66ae40ef12989b1032e0127aa849275f40b3086805902ac97e05540878339c621b686ca44340530dd84c9009d69641480aa014802665ca37604980b218f92163d28c620218d9e15a80b682e8a1216380061f69f2502dc83e49140875a5914e024808624692e2074832627a40ab5a58ce602c92d5021c0aa808405300996964148ce60bb812602c863e0148c2a31f8a2601080861798e121c0823e19040535a58d5e00989b602c8df629b869e0149bf66cc81a27c4405302c969600989b637d8a6e3578d020149f3a7d59d127d980b66bd8c26)) (q (ReplayFast.packedGroup 6 0xa860a2dc8b52285826e05e823d003c00e107833d02ec0da00140af02280ae001804612580ba7a18de20118496001800a02e9e86376823902bc08a02b8006376905602ec07e1eb40af0029d460229a7e001823a11b89ca22f823e285915d022c00a0018dd23718239019c37a0f383f60ff802a019400b001804a6d78009019c00242f400b024921a453800a273819e0e0400b001800a3748dc6473400b66d8926001889622388da0078dce187a49e1eb8ef1001c15a0028066249898a0014073247823d019c15a002897e37080ba03a823e001cdca2858005002c2fe02b806601c808a00291e603180ea08f909e03740c705684b60bf40af0198072022800a479815a02e84b625d869e03181a2038408b66a81b6193407301999ae2139b5e02e400b0198046022818e0bf81b62138066037894605684b60028071022c066023815a049869e8a989462d78c7a03984da0a190a201c913230d8cb61dc407302e8fc5019d2da06d815601982fe3129b3e43b406705681561a7806608f80ea4b69dc602b811601182fe445816a3759f11019d2da77180ae045804673d806605681561a79efa04988aa069960602285de7129d2e3519f02072807215d81be5d6a83a3ef41bf30b9cf618881bd072c04673d8c1a019907e3efa79e0c385761888c2e06fe1527b641a72838159063dade1239abd05ed8d667988be67d416b7c29ef633385cd039c1260a082dd038c0464b6848e8a99abd02ec07e1eb858a08e81b663598da6cc802a37280464b6848e0239abe453812631e854a0bf409f283823d001c7ae0019b3200981a20379bf5020c07e1368de202092163748dba1eb82da782a046415823e1498126281818e6fd4083283a3520b6823d00ac02a378808201f802a37882fe047809e02e897a25880e606d98d66369abe12e82822ca85ae16840bb027802a3788dca0118db28a980ba22a81b6038409f00a8de2372804636c9ade7719f0a05aa2a678d850e027416b378897612840eb6b7840a7c040e700a8976283823e11a8db211c84f62518dca0118de210d809e03940e36b79aa26c89abe300848e15640bb08f8f7e286846a11c8996333866202e9ade6af84f6792905a123a79102ec8522af850e78d409f33380ae3a88f0a168402b00a823a10f809204780e290582e63138dee02e8f7e027a4d22b389224018aa2225827e080a7220798e9e384951102ec23a9058046251801612e80e602e9f027719efe3429e3502ec1be77da01202e9e71039dade6a89b2202e9abd038c02a020c42600c402b36d8dce00aa3528a6808100ac02a096804603888aa039802a01181ba0969df6806a01230089e6747910a79c8fb20b58d8e45740e300a825a054808308ea822024823900ac23a16c804a00a80923df9396882800d00ac23a16c804a020809e66da72e00a40832b389222a485ee8ad823a218885e28885b201291669cc960647a8b328318b6a493a29a08e85b21eb80821689055020db5e16c400300786be036807e000823a0208db6373804605a825a012842a0278f7e9a58ace22a85ee05e90ce03880ea0699bed05edb1e77da01a80489e630091067478a4279ca54e40d9be105ac07e000808216c8031039daa26c89b2a27991062ee82ad020c7ae0729b31000c07e1eb80da1af89ca3788dd236e8f5e6cc9e0a011a04602b800216c842a02089e64418a421999ff5020c8aa0b6804a3df40030118c0231987ae6cc80ae685825a05a88c603988b2131915e0009192862808278986ce19a839a1ef832d05ac25a30087ae6cc9d1e08a40eb0699b966f98c021a480929cc9ba1038daa26ca9b1e3299a59036c07e37687ae6cc8dda1eb8dde07240d30dd843a39340c31eb80421d9875a046409734c8179020cc660e2a47901bca8208ba7b500ecb96168403301b807e00c8152053825a00581ea132803a02084a20bf83e6162816a0ed408300c806e054825a07a84ca01f80be030a32a11f83b63758e8a147403301f806e0fb81ea0be80320bfa32a11f807a0ed83f23758db218683c20348ade03d8b320368082025824a1118af62be8676147a2a6158409709882a207f84820258149036c21a0898246052858a084408301e81ea03d8b322b78082120851e2bd8afa4744083020839e121a70e0928d1e0e59f15034cdd60bf807e4328a1a0e780da092848500cc06e0fb81ea0be807e82e83b603480321c78192183815a0458dd6281809e08f80ea11a9ade0e59b21034c21a08886de052815a0378dd60ac403301b83ee07a803203489da3da40d3047807e07f8bca2ed86de8ff815900cc07e82e83b601b83ee07a8032022824a07f80d21f4811500cc07e01b83ee07a82fa82e83f20ed811e03880020558c4a045851e969807a99192ba7a482561fb8a6e375a51e11988ea32ea26600c97460eb40e301f806e0fb81ea0bea0ba0fc83b6047808e8a980de027a70e7c59206094839634791c61f480ce09f810a0a9a4c2038425312a9c79034c2fa) (ReplayFast.packedGroup 6 0x754103024815206b40870218271039d04a0b9843a2e340e30b080e603840732018dd601c40f70378ad206d405b04080f6016414b11481cd045c22204540c3310920d00fc22200ac21a052400f003803e030401b006802a0b041f79d581cd07cced216841e736fa35200941e329a81cd03fcb9603f41cf078807e07341e32e082d282e8405045c1162aa41d7054887900bc3760828ad22d6843a85d802e05c8b2638041a7068844206941cf073a0ba50b41cf0b1832101ad0fe01a410b09f8109072cb5a25741b32d681b106fc07a38140ef01e80ed043c10e00041bb47d8155034c092034402f00b820d06dc8aa21f41af22a8875069c91208f41a3281823d067c8f208f419b23d823d063c8fa08f417b237823d05bc8da08f416b330823d056ccb208f413f217823d04dc86608f413332e823d04bc8ee08f40f703d823d040c10208f411b2b3823d045c89608f4113224823d041c07a20440ff0ba8351036c0da6d540fb42b902e0ee85d103ad0760119f021239e75018c062000402701e8025039daca22d88c26b140e37aa9e9e22e9acd001c91a08f80e203980066b940e722d88c26b840e3246823e7cf9aea22e9f2d032c9725e9404b007804a45b8611006c002032891a08f9aca1248019036e09222fa07500fc03e00040d325da239031e0a26da88be82040c37aaa08e126a01100ac00200a80c222e9d761249e9d030cf36000402b4bd8001003c0020038b3e00a88ba1269e9d00dc03680840bb189932d017c45a01740b798e811902bc2ba06d81aa694409702581b60679bbd025da6206a9af1021c1b60679bc101ec0c201e83ca3cc813e91780d901ec0863d6807a025801e02b80b63d38f320f281ce917879a8ca8386044a72201085f239383aa1b2921d02dc0ae01e83760f28f3235e821e05ba3020a38b022f2a26a3c740af0218f5a3d38119025c09602b83ca3cca37602d409702b83ca3cc8d7e8dd87ae455a3aa1678b6e39c8ece36284323cc809502bc7fe02b87fe0f183ca3cc80c691780d202e8bc62f58bf22f88eca39c8e1e3418f1e01e83ca2ea827a2de80420368e4e04483360e1834204d85c61b29bc502ec07a0f280d22ea8f3202ea45e03889021ff83c601e83ca3cc837601080da3929dc204483360e18a5e17186ca7dd9f727b583da6f340e301e83ca0348baa3cc80ba91787fe0f183e216080421088132107a1c617840d30f28f3201e80ba09ea45e0bc8fe22ef8bc60a2a4ca08da19a4cc40c705480bb3cc83ca02e919610c87ad02ec7fe02bc0ba0b28085025c152025408702187fe0368339021c08602b83a20c140af02b8f320f291963b4829297c8fe234c81e21c280d203183e201e87ae3bb80e27839de61f786d204840d303183e20f28f328dd83c607883320388ea9031c7fe0218f320f281e28dd807a0e380ba465890204b40870398f320f281e202b87ae3ba82aa8dd83c63b4807a200838e057828602180c635e8f2a29f8a9e39c980a89a89aa82d80fe24f81fe1ce882a27140873cc83ca078a37601e899606480d20219bd1039cf320f281e202b80e28dd83c61eb82aa01e83e2200813e1a290223fc901a32b87ba057852e4238d3e0d18f2a5d49015038d26203e40c7031834901ec07a030c0ae1ff80c101ec07a3d580c30b280c101ec07a1ff80c30f28f32038a37602ea0ea3bda2f635e9c86986407b1eb8eea3bb80e60f28f32038a3760f181e23b4807a0aa815e03a8f520e380fa39982161ee908e0a18e4e010876616c815203081161ce810634c831632f98a63128425045cf3207880fa1af85c21388686719902634f8d7a3e281f22698349041ced21ce900211892a103ac2aa04f40e70f28f3203881e205c40e382e80b5037cade08f40bb02e8139036c7fe01087ae1d483223d3832502ec0ba0c240b71eb880204680b610140c73d49889030c32a030987a3d49875030cf5a3c1407b01e840e10683ca1eb804204180c610b876a03040c70f280c61da823e1ff83763cc815210e832a94483be34081d60fc40c708f87fe01083760f287ae3cc815210e832a94483be08c819901ec07a0f28b7a3cc8256092837605c8e7e39b82a62c08f2102ecf4e0c140b71d4804102bc7fe0ce405f0178bea2f48be23f38155017c1563378bc22f482f6338991e41180b60178cda2f88bea02e860202b86de158a5c60fa836d02bc0b602b40bb0558cde3388bc22f482f664790462fa874102dc1563378735017c0b60558cda2f88bea2f48d2a3e9856601792a502bc43202b405f09d81ba1b7805d02dc1562f88bd22f08bea4078cda34a8566055897e485811e02d81ad022c156049820611d808398f806716883ca03b403f6b2849a494a06d00adb5a22ea079003c8c222d9b421269ac5002c1f66ad40077ca88be7cf4003001800e00292b208e825a0f3837a00f80660008a166c19fa61139fad003c02a00180ae14ca3de003402b001800a02e823a02b8082001800a08e825a0de8126007808a))))) (q (q (q (ReplayFast.packedGroup 6 0x8d4807a27c86326c29cb609b8d9a00d40830008b5e005a0ee8d4807a0a6844247e8d9a13b406318ca32900ec1528d480862d78062000801620d852a26491fe24d803a104825900ec44a03b80a200e80821688e7e05c40870188d3637191fe02b406302280022d7809e0188dbe0548016264893621380a1018c09e8d4807a000806237c80b235a8152021881d018c09e8d4807a000831202b8d36051809244f806205a84d102ce35201e800237c8152447881d027e35201e8dc60078dda4ac809e054408b0548b5e02ca352000801602d8dbe369899224d884e168808a0788e724ba87b500ecdbe07a8cbe00e808902de352213802502ce35201e80023718dda4ac8152012905502bc1e634d4003000815100ac02a07340ab07c81cd020c08207340a31c18205027c706061409b0dc81cd025c59607340931c184bd021c70648b406f42381cd019da86073405f1c191ad015cc72073404f21181cd011c83a073403f0a181cd00bc1660578355000c03e053814601b897e258897a000922e46291462f8994a4bc87ca4118671000c97e00f8432011800201b81ea00b84da02a884e03a81ba0c691e24aa8c020de8056013a83602884c900fc07e0a1805e00f802e98f8286017807a25f806e019999a1688181019c07a25f806e16881d100fca8a00f405f01e800201b897e07a802e017881e36ca5d6132405f00b806e25f8146000805e0198ed21f981ea021808e3a28ed21f98ed60f584021aa8c8215a408f1b780be04240872c28b16051918204283b1019c24e8f0405f0a1806e25f994a4bc999a3b4807e0194003053806e25f81ea00b908600080421d9805d01bc01e00b406b492805f01f80b500bc02e374a352378807a07b802e8d4807a005809e3778de2374826a72f8002031849a017806a01b88be68c81d901bd8f6076406b68e81d9017dea61c59ad500bc02e017808e00bc0aa049802d017c162708805e000810e01b897612284a601a9ea101bc976017810e117806b8d4809e01e88be2078dd603a405f25f81ea051802e13280f23a240570119dc61239db500fca96666402f01a80a900ac2927078c5d008cdfa0308025004c01e02480e600f805600b805e01b835a021801200880f600a40870de817213f402b0048056008803e0de802e2f580e6017806e0d68086322835e3238bde00a8aa9021c0e628b8a2244b809901bc01201b8bde008807e00e8df501bc01237b80223248112262887900bc02e015801237b84c2157402f004805637b8d36008a23a37d80e601782ea00b86e6168405700f837a0048022039805e015807a0248152947a23a21e8a2202180960ba8a2602b80b22a680d601b961a1158dbe05540b3288807a0de83022de98c201081721a385a267440af3f48e163828172208409705e818e01e80e601798c63188dbe07a8156115809600e8aa9025d8c62a9811602c40870248012008815221e8159015e3520158012008815a0248879015c03e0de801200886e206380922e489862d2a23900fc03e157801201584c237b4057054a72a082801200881ae05a8152004802252e80e69ca81ae063803e9318e0a38484160db403f0248012008815288e820a0048022054a23a06b811a0ba803e0d381b100fc012008815288ea0ba1b983b500bcb964a5402330fa32d004c07e00f8012008879a0ed40230048102066812e082826600b4013008801200f810206680e606880d20648c46021805602b408701580960bf405716c83b5008c10203481362f38295004c0e60218092040819e0048022066854a10982ee00f90860ed402300482ee115810206680e6021819e0159c8e116842600880ca04d812e2fb40cb0bb80fd008c09200480e60218102066819e0158426153802203285a237a405700f80120248055021c022040808604d80d1021c03e166801214d805711582ee03e4023040813e004819e05b819a04b80e60158022130845a0078dea0bb803a3cb85a1008c01e1308dea021801e114845a0bb854a10980222898c923a08e7a9d083f9021c01e11682ee15a8086289835e0b840870bb80232f58021015c07a14e855236c8085004c0e6015801103ec2be0ed409b66d8155015cdba07540130078012039815601e81020668dca0214013039815666d8012040819e047815601e855e2db80ce3018dca0159f26724a05681981b675b4013039809a00781563728011026c0e602680f9075cd9e05540fb03e807a00780e6040819e05585661578b6e05099b60338c063729e5273b9ece7119eba06dc64695540fb03e870e073968e44a9226039810204b87362c58ed60078156159855e02487d2077927103ec0e6026cd9e007815500fc07a040819e06680e603e810204b819a0ba809a00f825d025d1a2025409b06d809a0de807a040819e06680e607f820a02780423dca4222ef81d60078de20da81fa19541d70ac87d202b864a02541b701e8102067819a03980fb4488de203e410304081ae311a6b106bc092) (ReplayFast.packedGroup 5 0x4184007000807e00580063bf40130be8105001c0023c2800a01f949e1b694761d78b468d6800607183d270587860418aae00f8096082903d003c00252894765298362504400b01f800a0b2813a00083920be800200990e643d90e232b837e005829e2ac830a0f78a027e4884200382ce5338041003c002037802200990de876837e27b801205d839201f8016089801a0d5819200b800e1dd89a604a888634f966628b8e2e64281420168071006cb7606981a21108132056a2e24048019008c0020084027000837e27b8392005997e0be829d004c0020b28012008c13a0df89ee2cd80160c28ac22e290e23fa895a3c0806e0f740130b2813a00082ca0049a9e0a780160df89ee65f90e23fa80224888041008c2ca0e4804e2c7802236080a68f04023000804e3ac814a0b2804604a837e00780160d5924234f80261574013000837e27b8b360058022004835634f8d7e24b8a5a267812a3c48eb23b1804d009c566033814206240233608011006e7d6289401701f8079002c00a0c1400f2748b3624b8d4a296899e8bc8f1a1f18139002c00201e83660658121001ce361d79b461688815000c152001801e001a35201e8016096803a0008026090804a008801a03882c20f3800e3688dce036800a6db89f214396bd009c01600e800208e8023001825a03c8051001c06a005803a0008022001824211e4007000803a051a352001802634b90fe017802a37d809a168402b0018146009805e00f90fe3498d2e0dd80222d7a35201e8d9a35d99ce25b8055009c006000803a8d48dee37e911e35f85a1001c002005803a0088006020806a8d4802637b8dfa02e85a235fa78607d87560704027005803a00080220018572008806a005a35200e8002251802664790a694692a6366802a1d5803e02aa2b100adefa00c9cf67c2837a01d40238d4800216380220b982ee07a838e00992a636689f2278829a0e9402301a801600e8002008824208e402300880360518061008c08a1628002051a35200e814e0218022023802a0ed408f01a875600c408702182b5022c0860ad83e5021c08627c814600d806206a800201a82426f84087000814600d8062163858a8d4839a0d289de06a9be2021849e0f59b85021c58e8d4857a0c7800201e9c0e6f884a67018d9a15a406302f80620624037163857a00080160518b5e8d48932534900a05380360c79b0a05f8d820238b323868aed00dcb5e005800224c94d24028a2a020a0ee2dd8146)) (q (ReplayFast.packedGroup 2 0x693ce161878a4198aba004401b0078046163806e008400700282c6000800a01f801600194a63bf875e006801e23391c23b281be0728592008ce4e7c3401b000807e0dd93ce00682fa393401b000800a161807e51d801600194a63bf8b461d7949e1b69fba7c386fa01981be830877e) (ReplayFast.packedGroup 1 0x82e804200282d20028002388a6b20b1807e5248e3e5284003000807e00280060b1949e50494760dd80163bf800e1d7871a))) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2275:=zu 43 1 [42,47,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3551:=zb 23 5 (by decide)
  intro h8 h16 h70 h76 h78 h90 h94 h95 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33212 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 24 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1029,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1029,Z1029⟩,⟨(R u16 Z1641 16),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,33,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u76 Z182 76),(zb 48 5 (by decide)),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1158,(zp true [19,22,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1880,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1880,Z1880⟩,⟨Z2734,(zp false [17,23,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z492 78),(zp true [19,35] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1306,(zp true [21,28,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2080,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2080,Z2080⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z904,(zp true [37,47] [16] 1 0 (by decide)),Z904,Z904⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk109.2.1.1.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3182,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 28 5 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z1064,(zp true [14,31,37] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1731,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(m.conC 3 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1181,(zp true [19,31,38] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1939,(zp false [17,51] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨Z2802,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2802,Z2802⟩⟩,⟨⟨(R u76 Z594 76),(zp true [22,37] [32] 0 1 (by decide)),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1323,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1323,Z1323⟩,⟨Z2200,(zp false [53,57] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨Z2971,(zp false [20,23,39] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z960,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z960,Z960⟩,⟨Z1520,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),Z1520,Z1520⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3270,(zp false [23,39,53] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 5 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1095,(zp true [14,37,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1782,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z346,(m.conC 7 (by decide)),Z346,Z346⟩,⟨(R u8 Z1207 8),(zp true [19,38,47] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1986,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),Z1986,Z1986⟩,⟨(R u120 Z2823 120),(zp false [17,39,53] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1382,(zp true [22,28,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z991,(zp true [14,19,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1575,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨Z2435,(R (zp false [6,17,30] [] 0 0 (by decide)) u95 95),Z2435,Z2435⟩,⟨Z3326,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u70 Z1131 70),(zp true [19,21,31] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1856,(zp false [3,17] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨(R u120 Z2673 120),(zp false [17,18,57] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1254,(zp true [21,22,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2047,(zp false [23,53] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨(R u120 Z2878 120),(zp false [18,23,24] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z776 u95 95),(zp true [31,37] [32] 0 1 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1414,(zp true [22,47,62] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk45.2.2.2.2.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z1007,(zp true [14,22,31] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1591,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,23,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3496,(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 25 2 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1033,(zp true [14,26,47] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1647,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1647,Z1647⟩,⟨bk49.1.2.2.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1162,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1162,Z1162⟩,⟨Z1884,(zp false [9,20] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2755 u56 56),(zp false [17,23,63] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z512,(zp true [21,38] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1311,(zp true [21,31,41] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R u120 Z2089 120),(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z908,(zp true [38,41] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1471,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1471,Z1471⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,27,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3232,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 30 1 (by decide)),(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),bk65.1.1.2.2.2.2⟩,⟨Z1070,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1070,Z1070⟩,⟨Z1756,(zp true [35,38,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2574,(zp false [9,23,53] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 57 3 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1190,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1190,Z1190⟩,⟨Z1960,(zp false [17,63] [40] 1 0 (by decide)),Z1960,Z1960⟩,⟨(R Z2809 u56 56),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u76 Z607 76),(zp true [22,47] [32] 0 1 (by decide)),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1327,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1327,Z1327⟩,⟨Z2204,(zp false [3,6,17] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [20,23,63] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z969,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z969,Z969⟩,⟨Z1526,(zp true [26,28,62] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,39,57] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3277,(zp false [23,51,57] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 35 4 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1100,(zp true [14,41,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk107.1.1.2.2.1.2,(zp true [38,47,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2626,(R (zp false [9,30,63] [] 0 0 (by decide)) u95 95),Z2626,Z2626⟩⟩,⟨⟨(R Z350 u72 72),(zb 62 0 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1218 8),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1990,(zp false [20,53] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2839,(zp false [17,51,54] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [26,38] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1389,(zp true [22,31,47] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3065,(R (zp false [20,30,57] [] 0 0 (by decide)) u95 95),Z3065,Z3065⟩⟩,⟨⟨Z995,(zp true [14,21,28] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1579,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1579,Z1579⟩,⟨(R Z2483 u80 80),(zp false [6,17,63] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3357,(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 44 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u70 Z1140 70),(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1862,(zp false [3,27] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1275,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1275,Z1275⟩,⟨Z2051,(zp false [24,63] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2882 120),(zp false [18,23,63] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [31,47] [16] 1 0 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1422,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1422,Z1422⟩,⟨(R u107 (R u76 Z2272 76) 107),(zp false [3,20,53] [] 0 0 (by decide)),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨bk109.2.2.2.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1017,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1017,Z1017⟩,⟨Z1626,(zp true [28,47,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,27,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3503,(zp false [27,51,63] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 3 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1037,(zp true [14,28,31] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 53 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1166,(zp true [19,26,47] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1888,(zp false [17,23] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2760 u56 56),(zp false [17,24,63] [] 0 0 (by decide)),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(zp true [21,47] [32] 0 1 (by decide)),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1315,(zp true [21,35,41] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2946,(zp false [18,51,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z932,(zp true [38,62] [32] 0 1 (by decide)),Z932,Z932⟩,⟨Z1509,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z1509,Z1509⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3260 u95 95),(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 31 1 (by decide)),(R (zp false [30,54,57] [] 0 0 (by decide)) u95 95),bk1.1.2.1.2.2.1⟩,⟨Z1077,(zp true [14,35,47] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1772,(zp true [35,47,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.1.2.1.1,(zp false [9,24,63] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u8 Z309 8),(zb 59 2 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1197,(zp true [19,35,47] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R u70 Z1973 70),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2815 120),(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1362,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,6,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [20,27,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z982,(zp true [14,19,26] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1534,(zp true [26,31,47] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,51,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u120 Z3299 120),(zp false [23,54,57] [] 0 0 (by decide)),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z88,(zb 38 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z88⟩,⟨Z1108,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1108,Z1108⟩,⟨bk107.1.2.1.1.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2651 u56 56),(zp false [9,57,63] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u8 Z359 8),(zb 62 3 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u120 Z1231 120),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2018,(zp false [20,63] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2870 120),(zp false [17,53,57] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [28,31] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1400,(zp true [22,35,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3074,(zp false [20,33,53] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z999,(zp true [14,21,38] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1583,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1583,Z1583⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3418,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,(zb 47 1 (by decide)),Z141,Z141⟩,⟨Z1150,(zp true [19,22,28] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1869,(zp false [3,39] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,47] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1280,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1280,Z1280⟩,⟨(R u8 Z2058 8),(R (R (zp false [29,30] [46] 0 1 (by decide)) u94 94) u95 95),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2886 120),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1431,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1431,Z1431⟩,⟨bk45.2.1.1.1.1,(zp false [3,23,33] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3163,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3163,Z3163⟩⟩,⟨⟨Z1021,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1021,Z1021⟩,⟨Z1630,(zp true [31,35,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.2.1.1.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3519,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 27 1 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z1041,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1041,Z1041⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1175,(zp true [19,28,47] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨bk109.1.1.2.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2773 120),(zp false [17,27,53] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1319,(zp true [21,37,47] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2155,(zp false [33,63] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2958,(zp false [20,23,27] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z941,(zp true [41,62] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3264,(zp false [23,33,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 0 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1090,(zp true [14,37,41] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1778,(zp true [37,41,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.1.1.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z342,(m.conC 0 (by decide)),Z342,Z342⟩,⟨Z1201,(zp true [19,37,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1981,(zp false [20,24] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨(R u120 Z2819 120),(zp false [17,33,39] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z618,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z618,Z618⟩,⟨Z1371,(zp true [22,26,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z986,(zp true [14,19,38] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R Z1543 u14 14),(zp true [26,35,47] [] 0 0 (by decide)),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3318,(zp false [24,27,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 41 1 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u70 Z1124 70),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1847,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1847,Z1847⟩,⟨(R u120 Z2660 120),(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u8 Z363 8),(zp true [14,21] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u120 Z1240 120),(zp true [21,22,38] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2038,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),Z2038,Z2038⟩,⟨(R u120 Z2874 120),(zp false [18,20,23] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z750,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z750,Z750⟩,⟨(R Z1409 u95 95),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,18,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3105,(zp false [20,39,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1003,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1587,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1587,Z1587⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3489,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(m.conC 10 (by decide)),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1154,(zp true [19,22,38] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1875,(zp false [3,57] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z483 u12 12),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1301 u90 90),(zp true [21,28,31] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2067 8),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u120 Z2890 120),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [35,38] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1444,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1444,Z1444⟩,⟨(R u45 Z2312 45),(zp false [3,23,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,(zp false [23,27,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z1025,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1025,Z1025⟩,⟨Z1636,(zp true [31,37,38] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3540,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 24 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1030,(zp true [14,26,28] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R u16 Z1642 16),(zp true [31,37,62] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.2.1.1,(zp false [6,39,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u76 Z187 76),(zb 51 0 (by decide)),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1159,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1159,Z1159⟩,⟨Z1881,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1881,Z1881⟩,⟨Z2743,(zp false [17,23,51] [] 0 0 (by decide)),Z2743,Z2743⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(zp true [19,38] [32] 0 1 (by decide)),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1308,(zp true [21,31,35] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨(R u120 Z2081 120),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2916,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z905,(zp true [37,47] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1466,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),Z1466,Z1466⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3184,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 29 0 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨Z1065,(zp true [14,31,38] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1742,(zp true [35,37,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.1.1,(zp false [9,20,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 54 5 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1184,(zp true [19,31,41] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1943,(zp false [17,53] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2806,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z599 76),(zp true [22,38] [32] 0 1 (by decide)),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1324,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1324,Z1324⟩,⟨Z2201,(zp false [53,63] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [20,23,51] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z962,(zp true [47,62] [16] 1 0 (by decide)),Z962,Z962⟩,⟨Z1521,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1521,Z1521⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3271,(zp false [23,39,57] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 0 (by decide)),(zp false [33,54,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1096,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1096,Z1096⟩,⟨Z1784,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z347 u72 72),(zb 61 2 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1209 8),(zp true [19,38,62] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u70 Z1987 70),(zp false [20,33] [40] 1 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2828,(zp false [17,39,57] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1383,(zp true [22,31,35] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3047 u124 124),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z992,(zp true [14,21,22] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1576,(zp true [26,41,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u16 Z2455 16),(zp false [6,17,39] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3328,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u70 Z1133 70),(zp true [19,21,41] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1857,(zp false [3,18] [46] 0 1 (by decide)),Z1857,Z1857⟩,⟨(R Z2678 u124 124),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z406,(zp true [14,28] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1255,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1255,Z1255⟩,⟨Z2048,(zp false [23,57] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2879 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [31,38] [16] 1 0 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1415,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1415,Z1415⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,53,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1008,(zp true [14,22,35] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1592,(zp true [28,41,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,24,27] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3498,(zp false [27,33,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 26 0 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1034,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1034,Z1034⟩,⟨Z1669,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z1669,Z1669⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 51 4 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1163,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1163,Z1163⟩,⟨Z1885,(zp false [17,18] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R Z2756 u56 56),(zp false [17,24,27] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [21,41] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1312,(zp true [21,31,47] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u120 Z2092 120),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,33,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z922,(zp true [38,47] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1477,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1477,Z1477⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3234,(R (zp false [23,30,33] [] 0 0 (by decide)) u95 95),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 30 3 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u95 95),bk65.1.2.1.1.1⟩,⟨Z1071,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1071,Z1071⟩,⟨Z1768,(zp true [35,41,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2575,(zp false [9,24,27] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(m.conC 2 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1193,(zp true [19,31,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R Z1965 u6 6),(zp false [17,63] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2810 u56 56),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z611 76),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1333,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1333,Z1333⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,6,23] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z979,(zp true [14,19,21] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1528,(zp true [26,31,35] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.2.1.2.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3280,(zp false [23,51,63] [] 0 0 (by decide)),Z3280,Z3280⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 1 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1102,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1102,Z1102⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2628,(zp false [9,33,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z351 u72 72),(m.conC 6 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R Z1223 u56 56),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1996,(zp false [20,53] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2867 120),(zp false [17,51,57] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [26,47] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1390,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,17,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3067,(R (zp false [20,30,63] [] 0 0 (by decide)) u95 95),Z3067,Z3067⟩⟩,⟨⟨Z996,(zp true [14,21,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1580,(zp true [26,47,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R Z2484 u80 80),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3359,(zp false [24,51,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 44 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1143 u94 94),(zp true [19,21,62] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1863,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1863,Z1863⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1276,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1276,Z1276⟩,⟨(R u8 Z2053 8),(zp false [27,51] [46] 0 1 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2883 120),(zp false [18,24,27] [] 0 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1424,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1424,Z1424⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,20,63] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,24,27] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1018,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1018,Z1018⟩,⟨Z1627,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1627,Z1627⟩,⟨bk113.1.1.2.2.1,(zp false [6,27,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3505,(zp false [27,53,57] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 4 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z1038,(zp true [14,28,37] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 53 2 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1167,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨Z1889,(zp false [17,23] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨(R u120 Z2763 120),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1316,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [30,57] [40] 1 0 (by decide)) u95 95),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2947,(zp false [18,53,57] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R Z933 u90 90),(zp true [41,47] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1510,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1510,Z1510⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3261 u95 95),(R (zp false [23,30,63] [] 0 0 (by decide)) u95 95),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 2 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u95 95),bk1.1.2.1.1.2.2⟩,⟨Z1082,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1082,Z1082⟩,⟨Z1773,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1773,Z1773⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u8 Z310 8),(m.conC 8 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1198 u95 95),(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z1975,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1975,Z1975⟩,⟨(R u120 Z2816 120),(R (zp false [17,30,54] [] 0 0 (by decide)) u95 95),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u76 Z615 76),(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1365,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1365,Z1365⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,6,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,27,63] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z983,(zp true [14,19,28] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1537,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1537,Z1537⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,53,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3300,(zp false [23,54,63] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 3 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1110,(zp true [14,47,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1833,(zp true [41,47,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2652,(zp false [17,18,20] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z360 8),(zb 62 4 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1232,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1232,Z1232⟩,⟨Z2020,(zp false [23,27] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2871 120),(zp false [17,53,63] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [28,38] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1401,(zp true [22,37,47] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3075,(zp false [20,33,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z1000,(zp true [14,21,41] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1584,(zp true [28,31,35] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.1.2.1,(R (zp false [6,20,30] [] 0 0 (by decide)) u95 95),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3460,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(zb 47 2 (by decide)),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1151,(zp true [19,22,31] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1870,(zp false [3,51] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.1.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z455,(zp true [14,47] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1293,(zp true [21,26,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2060,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2060,Z2060⟩,⟨(R u120 Z2887 120),(zp false [18,27,53] [] 0 0 (by decide)),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1434 u12 12),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3169,(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1022,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1022,Z1022⟩,⟨(R u16 Z1631 16),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3521,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 27 3 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z1042,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1042,Z1042⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 54 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1177,(zp true [19,28,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨bk109.1.1.2.2.1,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2776 120),(zp false [17,27,54] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1320,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1320,Z1320⟩,⟨Z2175,(zp false [51,57] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2959,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2959,Z2959⟩⟩,⟨⟨Z957,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z957,Z957⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3265,(zp false [23,33,57] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 1 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1091,(zp true [14,37,47] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1779,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1779,Z1779⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z343,(m.conC 1 (by decide)),Z343,Z343⟩,⟨Z1203,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1203,Z1203⟩,⟨(R u70 Z1982 70),(zp false [20,27] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2820 120),(zp false [17,33,51] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1377,(zp true [22,26,47] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z988,(zp true [14,19,47] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R Z1544 u14 14),(zp true [26,37,47] [] 0 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3320,(zp false [24,27,54] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1125,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1125,Z1125⟩,⟨Z1849,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1849,Z1849⟩,⟨(R u120 Z2661 120),(zp false [17,18,51] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [14,22] [32] 0 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u120 Z1242 120),(zp true [21,22,47] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2043,(zp false [23,39] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2875 120),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1411 u95 95),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1004,(zp true [14,21,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1588,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3491,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(zb 48 0 (by decide)),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1155,(zp true [19,22,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1876,(zp false [3,63] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z484 u14 14),(zp true [14,62] [32] 0 1 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1302 u90 90),(zp true [21,28,35] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨(R u120 Z2891 120),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z883,(zp true [35,47] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u76 Z1445 76),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3179,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3179,Z3179⟩⟩,⟨⟨Z1026,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1026,Z1026⟩,⟨(R u16 Z1637 16),(zp true [31,37,41] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.1.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3545,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 24 2 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨Z1031,(zp true [14,26,31] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1643,(zp true [31,38,41] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,39,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z190 u72 72),(zb 51 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1160,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1160,Z1160⟩,⟨Z1882,(zp false [6,39] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2744,(zp false [17,23,53] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(zp true [19,47] [16] 1 0 (by decide)),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1309,(zp true [21,31,37] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u120 Z2083 120),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z906,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z906,Z906⟩,⟨Z1467,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z1467,Z1467⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3211,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 29 1 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z1067,(zp true [14,31,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1754,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(m.conC 9 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1186,(zp true [19,31,47] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1949,(zp false [17,53] [46] 0 1 (by decide)),Z1949,Z1949⟩,⟨Z2807,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u76 Z605 76),(zp true [22,41] [32] 0 1 (by decide)),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1325,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1325,Z1325⟩,⟨Z2202,(zp false [53,63] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [20,23,53] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z967,(zp true [47,62] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1523,(zp true [26,28,31] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.2.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3274,(zp false [23,39,63] [] 0 0 (by decide)),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 35 1 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1097,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1097,Z1097⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z348 u72 72),(zb 61 4 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1213 8),(zp true [19,41,47] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u70 Z1988 70),(zp false [20,39] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2831,(zp false [17,39,63] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1385,(zp true [22,31,38] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3054,(R (zp false [20,30,39] [] 0 0 (by decide)) u95 95),Z3054,Z3054⟩⟩,⟨⟨Z993,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z993,Z993⟩,⟨Z1577,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1577,Z1577⟩,⟨Z2456,(zp false [6,17,53] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3337,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1134,(zp true [19,21,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1858,(zp false [3,20] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2681,(zp false [17,20,23] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1258,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1258,Z1258⟩,⟨Z2049,(zp false [23,63] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u120 Z2880 120),(zp false [18,23,51] [] 0 0 (by decide)),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [31,38] [32] 0 1 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1417,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1417,Z1417⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,54,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1009,(zp true [14,22,37] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1593,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1593,Z1593⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3500,(zp false [27,39,53] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 26 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.1⟩,⟨Z1035,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1035,Z1035⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(zp true [31,38,62] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,53,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 51 5 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1164,(zp true [19,26,31] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1886,(zp false [17,20] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2757 u56 56),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(zp true [21,41] [32] 0 1 (by decide)),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1313,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1313,Z1313⟩,⟨(R Z2097 u72 72),(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1489,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1489,Z1489⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3236,(R (zp false [23,30,39] [] 0 0 (by decide)) u95 95),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 5 (by decide)),(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),(R u65 Z34 65)⟩,⟨Z1072,(zp true [14,31,62] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1769,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1769,Z1769⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z307 8),(zb 59 0 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1195 u95 95),(zp true [19,35,37] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z1967 u6 6),(zp false [18,20] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2811 u56 56),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1360,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1360,Z1360⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [20,24,53] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z980,(zp true [14,19,22] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1530,(zp true [26,31,38] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,51,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3283,(zp false [23,53,57] [] 0 0 (by decide)),Z3283,Z3283⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 3 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1104,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1104,Z1104⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2648,(zp false [9,39,63] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z352,(zb 62 1 (by decide)),Z352,Z352⟩,⟨Z1228,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1228,Z1228⟩,⟨Z2006,(zp false [20,54] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2868 120),(zp false [17,51,63] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1394,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1394,Z1394⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3070,(zp false [20,33,39] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z997,(zp true [14,21,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1581,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1581,Z1581⟩,⟨(R Z2485 u80 80),(R (zp false [6,18,30] [] 0 0 (by decide)) u95 95),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3413,(zp false [24,51,63] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1148,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1148,Z1148⟩,⟨Z1864,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1864,Z1864⟩,⟨bk113.2.2.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,38] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1278,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1278,Z1278⟩,⟨Z2054,(zp false [27,57] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨(R u120 Z2884 120),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1426,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),Z1426,Z1426⟩,⟨(R u107 (R u76 Z2275 76) 107),(zp false [3,23,27] [] 0 0 (by decide)),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨bk109.2.2.1.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1019,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1019,Z1019⟩,⟨(R u16 Z1628 16),(zp true [31,35,38] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3506,(zp false [27,57,63] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 5 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z1039,(zp true [14,28,38] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨(R (R Z1676 u80 80) u95 95),(zp true [31,41,62] [] 0 0 (by decide)),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk113.1.2.2.1.1,(zp false [9,17,27] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 53 4 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1168,(zp true [19,26,62] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1890,(zp false [17,27] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2764 120),(zp false [17,27,39] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1317,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2952,(zp false [18,53,63] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2328 109),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3262 u95 95),(zp false [23,33,39] [] 0 0 (by decide)),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 31 5 (by decide)),(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),bk1.1.2.1.2.1.1⟩,⟨Z1083,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1083,Z1083⟩,⟨Z1774,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,27,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z340,(zb 59 3 (by decide)),Z340,Z340⟩,⟨(R Z1199 u95 95),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1976 70),(zp false [20,23] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2817 120),(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1368,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1368,Z1368⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.1.1,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z984,(zp true [14,19,31] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R Z1540 u14 14),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,53,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u120 Z3310 120),(zp false [23,57,63] [] 0 0 (by decide)),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 38 4 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk1.2.1.1.2.2.2⟩,⟨Z1113,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1113,Z1113⟩,⟨Z1837,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨(R Z2653 u56 56),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 62 5 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u120 Z1234 120),(zp true [21,22,28] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2029,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2029,Z2029⟩,⟨(R u120 Z2872 120),(zp false [17,54,63] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z724,(zp true [28,47] [16] 1 0 (by decide)),Z724,Z724⟩,⟨(R Z1407 u95 95),(zp true [22,38,47] [] 0 0 (by decide)),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2241 107),(zp false [3,18,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,(zp false [20,39,51] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z1001,(zp true [14,21,47] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1585,(zp true [28,31,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3465,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 47 3 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1152,(zp true [19,22,35] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1873,(zp false [3,51] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z459,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z459,Z459⟩,⟨Z1296,(zp true [21,26,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨(R u8 Z2062 8),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u120 Z2888 120),(zp false [18,27,63] [] 0 0 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1437 u12 12),(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3171,(zp false [23,27,53] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z1023,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1023,Z1023⟩,⟨(R u16 Z1633 16),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3522,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z1044,(zp true [14,28,62] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1178,(zp true [19,31,35] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,39] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2785 u126 126),(zp false [17,27,57] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,28] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1321,(zp true [21,41,47] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2176,(zp false [51,63] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2962,(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),Z2962,Z2962⟩⟩,⟨⟨Z958,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z958,Z958⟩,⟨(R Z1517 u94 94),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3267,(zp false [23,33,63] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 33 2 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1093,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1093,Z1093⟩,⟨Z1780,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z344,(zb 61 0 (by decide)),Z344,Z344⟩,⟨(R u8 Z1204 8),(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u70 Z1984 70),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u120 Z2821 120),(zp false [17,33,63] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1378,(zp true [22,28,31] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z989,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z989,Z989⟩,⟨Z1573,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1573,Z1573⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3322,(zp false [24,27,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u70 Z1127 70),(zp true [19,21,26] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1850,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z1850,Z1850⟩,⟨(R u120 Z2666 120),(zp false [17,18,53] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u120 Z1245 120),(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2044,(zp false [23,51] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R u120 Z2876 120),(R (zp false [18,20,30] [] 0 0 (by decide)) u95 95),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(zp true [31,35] [16] 1 0 (by decide)),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R Z1412 u95 95),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk45.2.2.2.1.2.2,(zp false [20,51,63] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z1005,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1005,Z1005⟩,⟨Z1589,(zp true [28,31,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u49 Z2505 49),(zp false [6,23,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z177,(zb 48 1 (by decide)),Z177,Z177⟩,⟨Z1156,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨Z1877,(zp false [6,17] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R Z1304 u90 90),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2077,Z2077⟩,⟨(R u120 Z2892 120),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z894,(zp true [35,62] [32] 0 1 (by decide)),Z894,Z894⟩,⟨(R u76 Z1447 76),(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3180,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3180,Z3180⟩⟩,⟨⟨Z1027,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1027,Z1027⟩,⟨Z1638,(zp true [31,37,47] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨(R u113 Z2521 113),(R (zp false [6,30,51] [] 0 0 (by decide)) u95 95),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3546,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 24 3 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.2⟩,⟨Z1032,(zp true [14,26,37] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R u16 Z1645 16),(zp true [31,38,47] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.1.2.1,(zp false [6,39,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z194,(zb 51 2 (by decide)),Z194,Z194⟩,⟨Z1161,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1161,Z1161⟩,⟨Z1883,(zp false [6,53] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨Z2754,(zp false [17,23,57] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1310,(zp true [21,31,38] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u120 Z2087 120),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [18,30,53] [] 0 0 (by decide)) u95 95),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z907,(zp true [37,62] [32] 0 1 (by decide)),Z907,Z907⟩,⟨Z1468,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1468,Z1468⟩,⟨bk109.2.1.1.1.2,(zp false [3,27,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3220,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 29 2 (by decide)),(R (zp false [30,39,57] [] 0 0 (by decide)) u95 95),bk65.1.1.2.2.1.2⟩,⟨Z1068,(zp true [14,31,47] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1755,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 56 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1187,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨Z1955,(zp false [17,57] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2808 u56 56),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u76 Z606 76),(zp true [22,47] [16] 1 0 (by decide)),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1326,(zp true [21,47,62] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2203,(zp false [57,63] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [20,23,57] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z968,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),Z968,Z968⟩,⟨Z1524,(zp true [26,28,47] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3276,(zp false [23,51,53] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 35 3 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1099,(zp true [14,38,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 61 5 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1215 8),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u70 Z1989 70),(zp false [20,51] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2833,(zp false [17,51,53] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [26,28] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1388,(zp true [22,31,41] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3063,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z3063,Z3063⟩⟩,⟨⟨Z994,(zp true [14,21,26] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1578,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,⟨Z2482,(zp false [6,17,57] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3351,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 44 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u70 Z1137 70),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1859,(zp false [3,23] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1267,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),Z1267,Z1267⟩,⟨Z2050,(zp false [23,63] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2881 120),(zp false [18,23,57] [] 0 0 (by decide)),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [31,41] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1420,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,54,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1016,(zp true [14,22,47] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1625,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1625,Z1625⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [6,27,30] [] 0 0 (by decide)) u95 95),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3501,(zp false [27,39,63] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 26 2 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.1⟩,⟨Z1036,(zp true [14,26,62] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨(R (R Z1673 u94 94) u95 95),(zp true [31,41,47] [] 0 0 (by decide)),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,57,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 53 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1165,(zp true [19,26,38] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1887,(zp false [17,20] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2759,(zp false [17,24,57] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(zp true [21,47] [16] 1 0 (by decide)),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1314,(zp true [21,35,37] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2942,(zp false [18,51,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1490,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1490,Z1490⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3258,(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,(zb 31 0 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u95 95),Z35⟩,⟨Z1076,(zp true [14,35,41] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1771,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z1771,Z1771⟩,⟨bk49.2.1.2.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R u8 Z308 8),(zb 59 1 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1196 u95 95),(zp true [19,35,38] [] 0 0 (by decide)),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z1969 u6 6),(zp false [18,23] [46] 0 1 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2812 u56 56),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(zp true [22,62] [32] 0 1 (by decide)),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1361,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1361,Z1361⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2999,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z981,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z981,Z981⟩,⟨Z1532,(zp true [26,31,41] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,51,54] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u120 Z3298 120),(zp false [23,53,63] [] 0 0 (by decide)),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 0 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1106,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1106,Z1106⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2650 u56 56),(zp false [9,53,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 62 2 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1229,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1229,Z1229⟩,⟨Z2017,(zp false [20,57] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 Z2869 120),(zp false [17,53,54] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [28,31] [16] 1 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1395,(zp true [22,31,62] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3073,(zp false [20,33,51] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z998,(zp true [14,21,37] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1582,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1582,Z1582⟩,⟨(R Z2486 u80 80),(zp false [6,18,57] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3417,(zp false [24,57,63] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,(zb 47 0 (by decide)),Z139,Z139⟩,⟨Z1149,(zp true [19,22,26] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1866,(zp false [3,39] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1279,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1279,Z1279⟩,⟨(R u8 Z2056 8),(R (R (zp false [29,30] [40] 1 0 (by decide)) u94 94) u95 95),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2885 120),(zp false [18,24,57] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1428,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1428,Z1428⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3153 u126 126),(zp false [23,24,57] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1020,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1020,Z1020⟩,⟨Z1629,(zp true [31,35,41] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3517,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 27 0 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨Z1040,(zp true [14,28,47] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 53 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1173,(zp true [19,28,31] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨bk45.1.1.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2772 120),(zp false [17,27,51] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1318,(zp true [21,35,62] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [33,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2956,(zp false [18,57,63] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z936,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z936,Z936⟩,⟨(R (R Z1514 u94 94) u95 95),(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2329,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2329,Z2329⟩,⟨(R Z3263 u95 95),(zp false [23,33,51] [] 0 0 (by decide)),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 11 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1089,(zp true [14,35,62] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1775,(zp true [37,38,47] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.2.1.1.2.2.1,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z341,(zb 59 4 (by decide)),Z341,Z341⟩,⟨(R Z1200 u95 95),(zp true [19,37,38] [] 0 0 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u70 Z1979 70),(zp false [20,23] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2818 120),(R (zp false [17,30,63] [] 0 0 (by decide)) u95 95),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1369,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1369,Z1369⟩,⟨(R u43 Z2225 43),(zp false [3,17,18] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z985,(zp true [14,19,35] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1541,(zp true [26,31,62] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,54,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 0 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1122,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1122,Z1122⟩,⟨Z1838,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1838,Z1838⟩,⟨(R Z2654 u56 56),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [14,21] [16] 1 0 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u120 Z1236 120),(zp true [21,22,37] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2032,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R u120 Z2873 120),(zp false [17,57,63] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [28,47] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1408 u95 95),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2242,(zp false [3,18,53] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3078,(zp false [20,39,53] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z1002,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1002,Z1002⟩,⟨Z1586,(zp true [28,31,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,20,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3488,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(zb 47 4 (by decide)),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1153,(zp true [19,22,37] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1874,(zp false [3,53] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1299,(zp true [21,26,62] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨(R u8 Z2064 8),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u120 Z2889 120),(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [35,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1439 u12 12),(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3173,(zp false [23,27,57] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z1024,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1024,Z1024⟩,⟨Z1634,(zp true [31,35,62] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3525,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 28 2 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨Z1063,(zp true [14,31,35] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 54 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1180,(zp true [19,31,37] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2787,(zp false [17,27,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z593 76),(zp true [22,35] [32] 0 1 (by decide)),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1322,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1322,Z1322⟩,⟨Z2178,(zp false [53,57] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2965,(zp false [20,23,33] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z959,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z959,Z959⟩,⟨(R Z1518 u95 95),(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk45.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3268,(zp false [23,39,51] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 4 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1094,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1094,Z1094⟩,⟨Z1781,(zp true [37,47,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z345,(zb 61 1 (by decide)),Z345,Z345⟩,⟨Z1206,(zp true [19,37,62] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨(R u70 Z1985 70),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2822 120),(zp false [17,39,51] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1381,(zp true [22,28,47] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z990,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z990,Z990⟩,⟨Z1574,(zp true [26,38,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3324,(zp false [24,27,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1128,(zp true [19,21,28] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1853,(zp false [3,17] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2667 120),(zp false [17,18,54] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u8 Z372 8),(zp true [14,26] [16] 1 0 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1248 u72 72),(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2046,(zp false [23,53] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2877 120),(zp false [18,20,53] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(zp true [31,35] [32] 0 1 (by decide)),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1413,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1413,Z1413⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [20,53,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1006,(zp true [14,22,28] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1590,(zp true [28,37,47] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.1.2.1,(zp false [6,23,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3495,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(zb 48 2 (by decide)),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1157,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1157,Z1157⟩,⟨Z1879,(zp false [6,20] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2731,(zp false [17,23,33] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(zp true [19,28] [16] 1 0 (by decide)),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R Z1305 u90 90),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u120 Z2078 120),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2893,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z895,(zp true [37,38] [32] 0 1 (by decide)),Z895,Z895⟩,⟨(R u76 Z1456 76),(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨bk109.1.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3181,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩,⟨⟨Z1028,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1028,Z1028⟩,⟨(R u16 Z1639 16),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2522,(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),Z2522,Z2522⟩,⟨Z3551,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
