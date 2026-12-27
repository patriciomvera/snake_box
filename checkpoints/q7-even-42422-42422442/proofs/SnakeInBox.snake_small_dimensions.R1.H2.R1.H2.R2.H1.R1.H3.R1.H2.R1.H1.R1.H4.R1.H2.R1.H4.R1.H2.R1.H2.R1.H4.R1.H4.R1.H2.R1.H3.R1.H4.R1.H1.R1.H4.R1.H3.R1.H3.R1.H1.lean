import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s27532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (node (lf 1053944578863022218) (lf 1080947480969347096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197963) (lf 1144046255204073536) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 6567833613938326896676) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812294652502150) (lf 3539325) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1089971177395601554) (lf 9371783745845017919518) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353743) (lf 1153037514090479652) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084186217) (lf 6936777503711955402790) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893319) (lf 113260637044788) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276715) (lf 123151745187886) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 8560036922513145774088) (lf 14564270233) (lf 14564270233)) (node (lf 17114783987) (lf 8707664940288851722288) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368227) (lf 139648916504700) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 900819985864589366) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 6567779561946705330196) (lf 1892515) (lf 1892515)) (node (lf 70926889525313) (lf 9002866895261339729980) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 61026184060971) (lf 9371873814539030609944) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832738501) (lf 9371900864724097204300) (lf 14832738501) (lf 14832738501)) (node (lf 68726792429645) (lf 8781451909986754379812) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5301723143) (lf 927848735823216664) (lf 5301723143) (lf 5301723143)) (node (lf 31339638464533) (lf 927828392979054622) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1071972721200316458) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 9445777892120896274470) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118757524684948) (lf 1008913531129298998) (lf 118757524684948) (lf 118757524684948)) (node (lf 68723570860085) (lf 8322023470) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056415) (lf 9445525674049088651272) (lf 2056415) (lf 2056415)) (node (lf 140753999036632) (lf 8707718983484380266544) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 88859811120682653817520134) (lf 6715371531134182948888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 1008906380411404342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 8781415872393642328084) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 9445795918614033694780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 86864908632094) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 9372026976508780085344) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 8781496945983028166692) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 401423) (lf 954870333990141982) (lf 401423) (lf 401423)) (node (lf 93696104730989123407757334) (lf 92367298609192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 950373883201585212) (lf 581655) (lf 581655)) (node (lf 141303419117745) (lf 846770192461004842) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269909) (lf 116561319460928) (lf 1269909) (lf 1269909)) (node (lf 69823350956079) (lf 1008906378532012084) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305037) (lf 8707745983091911983112) (lf 15101305037) (lf 15101305037)) (node (lf 68727329366077) (lf 9445804919216218685488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57728185999399) (lf 83571205586968) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 8265069188806141919290) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 936830091722686484) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 9445804936808404729936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (node (lf 7583703081) (lf 1080950779504132126) (lf 7583703081) (lf 7583703081)) (node (lf 53331750395977) (lf 950349691261059092) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374758) (lf 8707908128071660404772) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 83418980840614172431630340) (lf 13086752814) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953443865) (lf 7527172394363048755240) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 8707529810309797806088) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 7674728333653995716650) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552427150) (lf 954876383787122766) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015844192414) (lf 109959484866612) (lf 105015844192414) (lf 105015844192414)) (node (lf 141302345441489) (lf 6936741461720796839950) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358887615) (lf 9445831941913494585394) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128104984289447) (lf 8264961083723387158552) (lf 128104984289447) (lf 128104984289447)) (node (lf 119311039013001) (lf 1080976068271767616) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960214593576) (lf 6936723459416915230756) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211577)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 7315267627) (lf 8265042148516679974936) (lf 7315267627) (lf 7315267627)) (node (lf 59928820162629) (lf 8855355999663247949896) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 7231916400593078714404) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 31339638579237) (lf 954849988058808350) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353737) (lf 950356289807319082) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186161) (lf 1044926379994841126) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10671546503) (lf 123156241842228) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610987) (lf 100059853537326) (lf 138001528610987) (lf 138001528610987)) (node (lf 761883) (lf 7231889363602151653384) (lf 761883) (lf 761883)) (node (lf 16577781943) (lf 1044931877552980016) (lf 16577781943) (lf 16577781943))) (node (node (lf 3557105701) (lf 6862900447727854010392) (lf 3557105701) (lf 3557105701)) (node (lf 1613893) (lf 1008906378532094006) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 7674584206371291693076) (lf 1990851) (lf 1990851)) (node (lf 17249067233) (lf 8707746011679214305340) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 8855446045267516456984) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 1080976069077368908) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 855774093315080228) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43433863667727) (lf 1080971123154092056) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325524299813) (lf 9371900839435329765406) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726246480931749908) (lf 950362887279837232) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363537) (lf 7010555475006696325162) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080595987) (lf 107214866481210) (lf 2080595987) (lf 2080595987)) (node (lf 8389140541) (lf 954875276826345518) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 936823494652919816) (lf 1728667) (lf 1728667)) (node (lf 8389615675) (lf 8707746005082144538672) (lf 8389615675) (lf 8389615675))) (node (node (lf 1035920284480454790) (lf 7600815246673852039192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 1144014369366966326) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 6936768486617095995412) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 8707800055974254477374) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 1006706695) (lf 1006706695)) (node (lf 3288719401) (lf 900806791724908574) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125265038) (lf 950356287525617672) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332567834702) (lf 8560145024297365651492) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 663561) (lf 89620801880094) (lf 663561) (lf 663561)) (node (lf 1107986125593821334) (lf 819747495453573160) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 1153024867290472508) (lf 1827033) (lf 1827033)) (node (lf 9445818464107209818288) (lf 7010609518202224869418) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1810581) (lf 123158389325888) (lf 1810581) (lf 1810581)) (node (lf 69823216705591) (lf 954865381221548084) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810637) (lf 8707800026287440527368) (lf 1810637) (lf 1810637)) (node (lf 114852675792889672121417788) (lf 936846584397103154) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727649128485) (lf 83567179104280) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 9371954898024021098554) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 7010609506107596963860) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 9445804950002544263272) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899151881) (lf 3195253) (lf 4899151881) (lf 4899151881)) (node (lf 16107577512) (lf 819741997895434270) (lf 16107577512) (lf 16107577512)) (node (lf 6510223437) (lf 1153044110086504468) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983758) (lf 9003074047650059616292) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295408787) (lf 123156241842222) (lf 14295408787) (lf 14295408787)) (node (lf 94902964506261946789871642) (lf 8855355982071061905448) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385241) (lf 6493992579054663139336) (lf 5973385241) (lf 5973385241)) (node (lf 13724904574675183108148) (lf 8560226092389193351210) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 532511) (lf 1144027568137027662) (lf 532511) (lf 532511)) (node (lf 139650796011678) (lf 113258019799092) (lf 139650796011678) (lf 139650796011678)) (node (lf 1153045214564909264) (lf 8707655914397899292686) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9445881521099733975230) (lf 1044938474622779448) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447385737) (lf 837753097870065688) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 1008919572671742016) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 8560036937906308562980) (lf 15638257833) (lf 15638257833)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 4094042149) (lf 7822338305145354944536) (lf 4094042149) (lf 4094042149)) (node (lf 12249124504285802504260) (lf 1008916276016054344) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943787) (lf 8781442902787499622436) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 734173610880778264) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 1144001175226941470) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080987069898653896) (lf 950362886877184042) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129454063665) (lf 7674692302657953431590) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677893641) (lf 10939760692) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150619963546) (lf 1008908577555300398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007643) (lf 9002776794681489833992) (lf 1007643) (lf 1007643)) (node (lf 17248985321) (lf 7010609521500759752752) (lf 17248985321) (lf 17248985321))) (node (node (lf 1026913085091496068) (lf 7600770210677578252312) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 8265042165009354391606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 6272640663966070390804) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 8707800054874742849596) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 34637770743823) (lf 9372026936926361485336) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 1008919574550937678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233612) (lf 1071946878650089508) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 927828394254614662) (lf 89620801290270) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 1080950780309930014) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 1004417077924724784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 8707655929791062081578) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 1144021520219095098) (lf 1269907) (lf 1269907)) (node (lf 35738356244535) (lf 1008922871206674478) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956932425629850) (lf 7231970428395444469768) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816747) (lf 8781587024572645507120) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786663461) (lf 819738698689396760) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 954865381221597242) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 6936777493816350752788) (lf 15906676901) (lf 15906676901)) (node (lf 3473695) (lf 8707908145663846449220) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 7583703087) (lf 1144001175226794014) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412365) (lf 950373879711924232) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 9445588739837034741796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 92369915904040) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 8264979106917989695528) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728711) (lf 1062965523287736382) (lf 1728711) (lf 1728711)) (node (lf 8255348851) (lf 8707709972986590625834) (lf 8255348851) (lf 8255348851))) (node (node (lf 4228112399) (lf 13087244352) (lf 4228112399) (lf 4228112399)) (node (lf 34638307647519) (lf 112155286831156) (lf 34638307647519) (lf 34638307647519)) (node (lf 778271) (lf 8707908112678497615880) (lf 778271) (lf 778271)) (node (lf 70927023726655) (lf 1153019369732112434) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 31339370061833) (lf 954846689523826712) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455614661) (lf 954873077803057216) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 9445579723841686962196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457327))) (node (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466419) (lf 7822239229252087496734) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 1004399484933111844) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 6936741474914936373286) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408773) (lf 13087244334) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559987) (lf 8855446054063609479208) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272277) (lf 7674584199774221926408) (lf 15101272277) (lf 15101272277)) (node (lf 134706416615636) (lf 8707908131370195288106) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 794649) (lf 1080987068958376032) (lf 794649) (lf 794649)) (node (lf 4362592305) (lf 123153624596532) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 7674692289463813898254) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 1153024867290284088) (lf 2105473) (lf 2105473))) (node (node (lf 8560081976655523119240) (lf 8855274908481676066840) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 1008922871206674496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241449) (lf 6936741473815424745508) (lf 15638241449) (lf 15638241449)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 1351112876781551652) (lf 9371864807339775852568) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 15906480331) (lf 8265069198701746569292) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 6936777502612443775012) (lf 1941613) (lf 1941613))) (node (node (lf 1679499) (lf 878301993096364056) (lf 1679499) (lf 1679499)) (node (lf 64324987412501) (lf 8265060166213724373022) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 950373881993625642) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991998988336) (lf 9002857875967457067046) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84628054252196339615170568) (lf 100066497396790) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222026805) (lf 113254932676654) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810635) (lf 7231916385199915925512) (lf 1810635) (lf 1810635)) (node (lf 1153056760913527000) (lf 8707709976285125509168) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 30239724216359) (lf 711652312329994264) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 8855364996966898057270) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 765693304271880212) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 8781695117560772362300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585063) (lf 7600815249972386922526) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858267791) (lf 1008922873085821012) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856929839) (lf 7231970443788607258660) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 927828394254614662) (lf 878304192522305566) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 65424767508519) (lf 918826688060964904) (lf 65424767508519) (lf 65424767508519)) (node (lf 974937) (lf 1062972119417978928) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 801734195918815274) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579275) (lf 113260637044800) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211759) (lf 131949717749806) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 8781496930589865377800) (lf 6241820749) (lf 6241820749)) (node (lf 1144052310303654074) (lf 9445777897618454413360) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 31339370061863) (lf 918817891967942680) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 1144016568389730362) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 9002812830075578630164) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195173) (lf 8781695128555888640080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 13355786375) (lf 13355786375)) (node (lf 7583834161) (lf 918821190502875166) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434569) (lf 1004392886386851854) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735759) (lf 8560226089090658467876) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7748434236364146507923) (lf 1008898686447255592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 1008898681950699560) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 1153051261945249900) (lf 2023647) (lf 2023647)) (node (lf 16846332147) (lf 7674701312056231444522) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014031999119) (lf 954875282128011340) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911309471) (lf 131948912050228) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 6936714440123032567822) (lf 1826975) (lf 1826975)) (node (lf 115457138711701987074490430) (lf 9002857882564526833714) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 97318121824421) (lf 1143997876691959832) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 1144024264971190336) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040680) (lf 9445831925420820168724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359031))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 92487031319406406334308386) (lf 9371765731446508404766) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573325) (lf 1004417077119418404) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 6936768496512700645414) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691241495) (lf 10939269172) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648939) (lf 9372026945722454507560) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272265) (lf 6494001586253917896712) (lf 15101272265) (lf 15101272265)) (node (lf 2023667) (lf 9445795908718429044778) (lf 2023667) (lf 2023667))) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 8657575997) (lf 837769590544482358) (lf 8657575997) (lf 8657575997)) (node (lf 1876131) (lf 9445579720543152078862) (lf 1876131) (lf 1876131)) (node (lf 70927023743073) (lf 1153051255569743928) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 3959808043) (lf 918817891968090136) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 1080987063388209216) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 8707628904894762926116) (lf 15638012073) (lf 15638012073)) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3424585) (lf 155655) (lf 155655)) (node (lf 1053944578863022218) (lf 83571205734424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 139646433460288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 792723698129174564) (lf 7449960491) (lf 7449960491))) (node (node (lf 900812294652502148) (lf 3359103) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1089973376418857106) (lf 900806791725056030) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085556937) (lf 1153044111160246308) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 9002812839971183280166) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282175639) (lf 113262784528436) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276699) (lf 8321925166) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777817) (lf 9445480638052814864392) (lf 1777817) (lf 1777817)) (node (lf 16577880247) (lf 9445534703238575964208) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 6198817661073102192664) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 918834384642506806) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 738671706507608084) (lf 1990891) (lf 1990891)) (node (lf 70926889394241) (lf 9445588753031174275132) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994343) (lf 8265096191712208519192) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906480325) (lf 8855446073854818779212) (lf 15906480325) (lf 15906480325)) (node (lf 8389501005) (lf 9002812838871671652388) (lf 8389501005) (lf 8389501005))) (node (node (lf 3154370575) (lf 1008895936929988632) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864357) (lf 9371873817837565493278) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1098994318964588586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 6567833617236861780010) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972861642219094152) (lf 1144014371850010678) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107771) (lf 139646432968750) (lf 8389107771) (lf 8389107771)) (node (lf 1826971) (lf 7674647250169005228040) (lf 1826971) (lf 1826971)) (node (lf 140753864818904) (lf 9445588746434104508464) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 127005875314855) (lf 756688304577249304) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 9371954895824997842998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 9445498659048394145812) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 9445804925813288452156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 819741997224280094) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125297862) (lf 1144037459111149664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 9002857874867945439268) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 663567) (lf 1008895937332641822) (lf 663567) (lf 663567)) (node (lf 105015642841255) (lf 1144006672784932904) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 1062965523153518652) (lf 974871) (lf 974871)) (node (lf 9445818464107210014928) (lf 1062942977796014122) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12684845205) (lf 123151745286179) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956063) (lf 1080963973643681844) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843421) (lf 8781532959386884407304) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658419804) (lf 9445831940813982957616) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727112241161) (lf 1143997876691910680) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 8265096210403906191418) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1062930883168108564) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 9445831958406169002064) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (node (lf 7583834161) (lf 86869740519454) (lf 7583834161) (lf 7583834161)) (node (lf 62127843418185) (lf 950352989795991572) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913796814) (lf 8781695104366632828964) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182981059645083369476) (lf 109964249595950) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511025036863824265240) (lf 8265042157312772997160) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002143725928598) (lf 9002677715489687502856) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 8560172049193664806954) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 1008919579315667022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139650796044470) (lf 954875276826345524) (lf 139650796044470) (lf 139650796044470)) (node (lf 9445746397716005191888) (lf 8707628892800135020558) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 140204578824383) (lf 855787287454646328) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128104447402121) (lf 8855256894083166552088) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 112158508154944) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 7010510435711887654948) (lf 16175145191) (lf 16175145191)) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 4093992997) (lf 900803496679899160) (lf 4093992997) (lf 4093992997)) (node (lf 100344827939109294114947140) (lf 8265069196502723313736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 7674638258362913259556) (lf 15906726059) (lf 15906726059))) (node (node (lf 1400971) (lf 3473791) (lf 1400971) (lf 1400971)) (node (lf 31339638579221) (lf 1008893184392560670) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229322191048) (lf 1004399485335765034) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722499121) (lf 1153012772662345766) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282224791) (lf 123158389325876) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 1008906378532012078) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007699) (lf 7674611221371986198536) (lf 1007699) (lf 1007699)) (node (lf 17249001717) (lf 1062946276330897456) (lf 17249001717) (lf 17249001717))) (node (node (lf 88255274414891845003001860) (lf 711652308303462424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 1080963973643763766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 8707601874500905631764) (lf 1990819) (lf 1990819)) (node (lf 17248952545) (lf 8781532987974186729532) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 34637770743847) (lf 1008889887736987672) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028331806735) (lf 1144026463994871884) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957302051044) (lf 936838887815708708) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113810124955787) (lf 107212585271320) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299797) (lf 8855446048566051340318) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704738771141) (lf 1004406082808283184) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363505) (lf 7231916403891613597738) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2080595979) (lf 1008908582051905594) (lf 2080595979) (lf 2080595979)) (node (lf 8389107765) (lf 1008918473160097838) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1044909887320424456) (lf 2056395) (lf 2056395)) (node (lf 8523833459) (lf 9445615768031868780592) (lf 8523833459) (lf 8523833459))) (node (node (lf 8486322021408760414342) (lf 7822176175558769311768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 900822184887844922) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 8707655917696434176020) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 9445795919713545322558) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688745) (lf 954849988058660894) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092016033906830) (lf 950362884595482632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834670) (lf 8707718976887310499876) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5436219401) (lf 107212987924510) (lf 5436219401) (lf 5436219401)) (node (lf 1107989974220062870) (lf 8264961092519480180776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 1153037515701092412) (lf 1777863) (lf 1777863)) (node (lf 9445818464106941382832) (lf 7231970447087142141994) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1810621) (lf 131952334995520) (lf 1810621) (lf 1810621)) (node (lf 34638576082975) (lf 1008908577555300404) (lf 34638576082975) (lf 34638576082975)) (node (lf 794719) (lf 8781587002582412951560) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 1062947375842525234) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338833158153) (lf 900803493190074392) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 1080966173472718906) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 7674692292762348781588) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 9445804952201567518828) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4899282953) (lf 3277173) (lf 4899282953) (lf 4899282953)) (node (lf 1966257) (lf 7379517371482252951582) (lf 1966257) (lf 1966257)) (node (lf 7583965261) (lf 950352990869733412) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 9445795905419894161444) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 123158389325870) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550665770) (lf 8855364989270316662824) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288969) (lf 6936714436824497684488) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101521842143284) (lf 8707800044979138199594) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 794655) (lf 1008922875703066708) (lf 794655) (lf 794655)) (node (lf 4362592317) (lf 1008922871206674484) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 9445525677347623534606) (lf 843877) (lf 843877)) (node (lf 9445881521099197104318) (lf 1062952873400696888) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128104984289417) (lf 7527109335172172431384) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 1080977167783411776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145189) (lf 6494019616045590200356) (lf 16175145189) (lf 16175145189)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 7315267621) (lf 8265060162915189489688) (lf 7315267621) (lf 7315267621)) (node (lf 14027432139) (lf 9371954905720602493000) (lf 14027432139) (lf 14027432139)) (node (lf 16846250155) (lf 9002803831672416895012) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 878288798956634136) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299827) (lf 8265042151815214858270) (lf 64325524299827) (lf 64325524299827)) (node (lf 696403) (lf 1004406082405629994) (lf 696403) (lf 696403)) (node (lf 70926083956785) (lf 8560136018197622521894) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 3825410069) (lf 13087244340) (lf 3825410069) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 1144016568389681198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608356753915930) (lf 9445498652451324379144) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248985305) (lf 7231970450385677025328) (lf 17248985305) (lf 17248985305))) (node (node (lf 1026913085091496068) (lf 7822131139562495524888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943859833552900) (lf 8855337975369133785142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 6494001592850987663380) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 8781587031169715273788) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122437) (lf 3408225) (lf 1122437) (lf 1122437)) (node (lf 61027123585067) (lf 1143997876692549656) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 9371954909019137376334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957302001868) (lf 1098968476816965668) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 113259295359110) (lf 107212987334686) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772796967) (lf 9372026940224896368670) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 1044951123838697520) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 8781442906086034505770) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 109962102112320) (lf 1269899) (lf 1269899)) (node (lf 35738356244527) (lf 1080987063388209198) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 7674692286165279014920) (lf 6510321749) (lf 6510321749)) (node (lf 17114816699) (lf 9445669811227397324848) (lf 17114816699) (lf 17114816699))) (node (node (lf 31338833174565) (lf 837753097467314200) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 1008908577555349562) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 7010564470111323176980) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 9445795923012080205892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 4362477609) (lf 819741997224329246) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434573) (lf 936823495659749384) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 7674728330355460833316) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422724115) (lf 819747502097350696) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 918826688061112360) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023635) (lf 1153044113307729988) (lf 2023635) (lf 2023635)) (node (lf 7852679219) (lf 8781496949281563050026) (lf 7852679219) (lf 7852679219))) (node (node (lf 86441664369572064459407374) (lf 139648916504640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672815) (lf 113254932676660) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843423) (lf 9445795890026731372552) (lf 1843423) (lf 1843423)) (node (lf 115457138711704186634747998) (lf 7010609522600271380530) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 57728186064937) (lf 1008889885857579032) (lf 57728186064937) (lf 57728186064937)) (node (lf 110514274869385) (lf 1008916274136809536) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 8781505944386189901844) (lf 1908841) (lf 1908841)) (lf 3522863))) (node (node (node (lf 110512261111943) (lf 3219847) (lf 110512261111943) (lf 110512261111943)) (node (lf 32439284441139) (lf 8264961087021922041886) (lf 32439284441139) (lf 32439284441139)) (node (lf 7584096337) (lf 950357388916310052) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 9002776811174164250662) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954846693886673028) (lf 139651063988270) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559979) (lf 1008898683830009896) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368585) (lf 8560027915313891016712) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 9445777894319919530026) (lf 2023543) (lf 2023543))) (node (node (lf 6510092313) (lf 123156242071648) (lf 6510092313) (lf 6510092313)) (node (lf 4362575929) (lf 1144037459110920244) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 8560136005003482988558) (lf 1925349) (lf 1925349)) (node (lf 70927023841393) (lf 1062953972912341048) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1044928033423917192) (lf 837753101896597528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 1080980466318344256) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 7010528450110397169700) (lf 16175145161) (lf 16175145161)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 8265069170114444247064) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432133) (lf 8265096220299510841420) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930637) (lf 7010564478907416199204) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1679493) (lf 878304192119652376) (lf 1679493) (lf 1679493)) (node (lf 33538930286629) (lf 918821193724297246) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990867) (lf 1044951123436044330) (lf 1990867) (lf 1990867)) (node (lf 111225898279995991730552880) (lf 9445579733737291612198) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84122774184073) (lf 107214598045750) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575931) (lf 116553870213166) (lf 4362575931) (lf 4362575931)) (node (lf 2056413) (lf 7674638242969750470664) (lf 2056413) (lf 2056413)) (node (lf 140753999134952) (lf 8781496952580097933360) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 88858040197222780681601030) (lf 9371657641756916432920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111478853765) (lf 8265096208204882935862) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 6936741465019331723284) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 9445777904215524180028) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3539297) (lf 1220741) (lf 1220741)) (node (lf 61026049777679) (lf 8264898036627138740254) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 9371954912317672259668) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 7674692301558441803812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 122889) (lf 89620801388574) (lf 122889) (lf 122889)) (node (lf 93694038668630720082395158) (lf 927833887449923624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729111) (lf 1153044112099770418) (lf 729111) (lf 729111)) (node (lf 141303419314385) (lf 6936777505910978658346) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550660251) (lf 113254932701248) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 1144046255204073518) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369941) (lf 9445579717244617195528) (lf 8389369941) (lf 8389369941)) (node (lf 70926889558125) (lf 8781713125362212110384) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 26940786663433) (lf 927825091356901400) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777927) (lf 8265042167208377647162) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 9445534687845413175316) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 9445777915210640457808) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3441009) (lf 10134610055) (lf 10134610055)) (node (lf 925745) (lf 927828389891833886) (lf 925745) (lf 925745)) (node (lf 5436465225) (lf 950352989393338382) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 8707800041680603316260) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 102265520603182) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 1080956277062369320) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826967) (lf 6936615357632695353352) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 8707718980185845383210) (lf 16443662515) (lf 16443662515))) (node (node (lf 999886538786652302) (lf 954875284275494988) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200551866551) (lf 8322023476) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 8707601871202370748430) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 9445579740334361378866) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 92919941079177) (lf 819738699360550936) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 927853678659469376) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 6272640672762163413028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424567))) (node (node (node (lf 756688309476966532) (lf 3441021) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 92487031301390908245950482) (lf 837756396404949022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595533) (lf 1062965521542905892) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084202577) (lf 8560081975002093977638) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 3691175943) (lf 13086752820) (lf 3691175943) (lf 3691175943)) (node (lf 138001394393267) (lf 1144006672785571880) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843417) (lf 747672308692598792) (lf 1843417) (lf 1843417)) (node (lf 2089207) (lf 9003083058147849257002) (lf 2089207) (lf 2089207))) (node (node (lf 352291) (lf 131952335093872) (lf 352291) (lf 352291)) (node (lf 4362543153) (lf 8264979114614571089974) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 8781505941087655018510) (lf 1925351) (lf 1925351)) (node (lf 70927023743041) (lf 1153055653616320568) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 90068884532267569981440010) (lf 927825091357048856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772262603) (lf 123153624596544) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 8781415881189735350308) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288686629) (lf 1143997876692058136) (lf 3288686629) (lf 3288686629)) (node (lf 1679437) (lf 7822338331533634011208) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 6936768495413189017636) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 918821190502973470) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178579145) (lf 950352991003951142) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 9445534697741017825318) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546515) (lf 116559171977268) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610995) (lf 139646432870446) (lf 138001528610995) (lf 138001528610995)) (node (lf 761931) (lf 6494019600652427411464) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 846773490995888176) (lf 17114783975) (lf 17114783975))) (node (node (lf 1466531) (lf 711652307498156056) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 927841584031465526) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 6936714443421567451156) (lf 1925315) (lf 1925315)) (node (lf 70926084087873) (lf 7674728343549600366652) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 8855392002071987912728) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611405) (lf 1008918475039309900) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873101) (lf 9445534696641506197540) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301854223) (lf 1008913529116033048) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864341) (lf 8265096195010743402526) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 1153037514493132842) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 792726996664057898) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118757524684936) (lf 1144021519950659638) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362575925) (lf 1008916274136809518) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 9002812823478508863496) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 7674728336952530599984) (lf 2056315) (lf 2056315))) (node (node (lf 819747502366670982) (lf 7379454317788934766616) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670170696942895236) (lf 1080963974449463350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 6567833605142233874452) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 9445831947411052724284) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 401455) (lf 837756396002197534) (lf 401455) (lf 401455)) (node (lf 8191291231262545068174) (lf 1144046255204171888) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 61029808201775) (lf 9445579732637779984420) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 5436219407) (lf 1008913529518686238) (lf 5436219407) (lf 5436219407)) (node (lf 105015642742935) (lf 92363272126504) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 1062972120223285308) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014896) (lf 1098971775351849002) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1548443) (lf 123156241842240) (lf 1548443) (lf 1548443)) (node (lf 34638576148527) (lf 100063880069172) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 9445615746041636225032) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419772) (lf 846774590507515954) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31339370061861) (lf 819738698689445912) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120437257) (lf 8855446063959214129210) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1098959680723943444) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 8781713156148537688168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (node (lf 1450152) (lf 1144001175226843166) (lf 1450152) (lf 1450152)) (node (lf 5436448841) (lf 1004417076045676564) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374734) (lf 9445777891021384646692) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10182981059645284720644) (lf 112163272884270) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1531963) (lf 7822338313941447966760) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 6125057697579801018376) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 8707746001783609655338) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 253977) (lf 113262784905294) (lf 253977) (lf 253977)) (node (lf 1144019321196298398) (lf 112158508154932) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1013431976714764496) (lf 6936768483318561112078) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204310388927) (lf 882808885621522488) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 97318121808009) (lf 819738703387082776) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906121) (lf 1144026463994478656) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 7231871364596804927524) (lf 132506789404873) (lf 132506789404873)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 7315218469) (lf 9371846792941266337816) (lf 7315218469) (lf 7315218469)) (node (lf 12249124497688531386436) (lf 8265096218100487585864) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16846282987) (lf 8560081973902582349860) (lf 16846282987) (lf 16846282987))) (node (node (lf 1663115) (lf 3506559) (lf 1663115) (lf 1663115)) (node (lf 64325255864371) (lf 1080950779504230430) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080978823360118984) (lf 950357389318963242) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084153425) (lf 7010609516003201613862) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12282159239) (lf 131952334995508) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 1080963973643681838) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 679963) (lf 8560054936911655288840) (lf 679963) (lf 679963)) (node (lf 16577896681) (lf 1098975073886732336) (lf 16577896681) (lf 16577896681))) (node (node (lf 92370051022980) (lf 7379409281792660979736) (lf 92370051022980) (lf 92370051022980)) (node (lf 46734412128261) (lf 100063880151094) (lf 46734412128261) (lf 46734412128261)) (node (lf 1597603) (lf 9002749779680795328532) (lf 1597603) (lf 1597603)) (node (lf 141304291786976) (lf 9445615774628938547260) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 9371954879332323426328) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 8265096221399022469198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152652) (lf 1044925280483213348) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113810124955783) (lf 1144003925751349272) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 1008893186271871006) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 950367285326413872) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 7674638261661448142890) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959676955) (lf 1008913531397734458) (lf 3959676955) (lf 3959676955)) (node (lf 1548474) (lf 1008919572671741998) (lf 1548474) (lf 1548474)) (node (lf 1663131) (lf 1062924286098341896) (lf 1663131) (lf 1663131)) (node (lf 8523833403) (lf 8560226095687728234544) (lf 8523833403) (lf 8523833403))) (node (node (lf 1035927981061849222) (lf 8264898033328603856920) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6912860231) (lf 918836583665762362) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 9445525680646158417940) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 8707800059272789360708) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 4362477615) (lf 1008893184392413214) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 1004406080123928584) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 8781505953182282924068) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 663601) (lf 1144003926154002462) (lf 663601) (lf 663601)) (node (lf 9076653868811560468630) (lf 8855256902879259574312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 1153024867290570812) (lf 2023641) (lf 2023641)) (node (lf 9445818463007429755056) (lf 7674692304856976687146) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120958896783508) (lf 131954482479168) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216705583) (lf 102262903357492) (lf 69823216705583) (lf 69823216705583)) (node (lf 778319) (lf 9002947931467330224136) (lf 778319) (lf 778319)) (node (lf 114852675792886373586534460) (lf 1071954575231483954) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57728185999397) (lf 918817891967991832) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 918844280247222336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 8707709960891962720276) (lf 16577781927) (lf 16577781927)) (lf 3408175))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16107577512) (lf 7527091324072197799966) (lf 16107577512) (lf 16107577512)) (node (lf 62128917192777) (lf 1004396186398179364) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 9445831934216913190948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295441557) (lf 131954482479150) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550665754) (lf 9371873823335123632168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 7010501413119470108680) (lf 6510288921) (lf 6510288921)) (node (lf 16443662549) (lf 8781587021274110623786) (lf 16443662549) (lf 16443662549))) (node (node (lf 6510092319) (lf 1008922877850550356) (lf 6510092319) (lf 6510092319)) (node (lf 70922862583869) (lf 116556554731572) (lf 70922862583869) (lf 70922862583869)) (node (lf 942183) (lf 7010609502809062080526) (lf 942183) (lf 942183)) (node (lf 9445881518900173848766) (lf 1071960072789655608) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 792726454291169416) (lf 7600896311467144855576) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262138234951729288) (lf 113258019799104) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 6567806592340562624548) (lf 132506789388489) (lf 132506789388489)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 7315365937) (lf 8855355973274968883224) (lf 7315365937) (lf 7315365937)) (node (lf 130305886871749) (lf 1144024264971616328) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 9445525689442251440164) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 107212584632344) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 9371846796239801221150) (lf 29140480991253) (lf 29140480991253)) (node (lf 942163) (lf 950363986388828202) (lf 942163) (lf 942163)) (node (lf 111225898279995991999184976) (lf 8707709970787567370278) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 31337759285257) (lf 139648916504628) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 109955995140142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 792708304966385672) (lf 1827037) (lf 1827037)) (node (lf 16443580633) (lf 7674692308155511570480) (lf 16443580633) (lf 16443580633))) (node (node (lf 125355399856260) (lf 8264852997332330070040) (lf 125355399856260) (lf 125355399856260)) (node (lf 117111747322053) (lf 8265060179407863906358) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 6494019607249497178132) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 9445669817824467091516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 756691601904173086) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 1144027563506499662) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1153011673150717988) (lf 1957999) (lf 1957999))) (node (node (lf 113260302033034) (lf 819744752982736926) (lf 113260302033034) (lf 113260302033034)) (node (lf 34638441930791) (lf 1144001175227432990) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1044957720908464176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 9002803834970951778346) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1532059) (lf 112161125400640) (lf 1532059) (lf 1532059)) (node (lf 35738356244511) (lf 123153624596526) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 8560136001704948105224) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 8707908134668730171440) (lf 16846315707) (lf 16846315707))) (node (node (lf 22542605918217) (lf 83567179055128) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 1080966172667019322) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 7674647256766074994708) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 9445804930211334963268) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 401449) (lf 86865713987614) (lf 401449) (lf 401449)) (node (lf 5436465229) (lf 1062965519663857672) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735783) (lf 8560172045895129923620) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 92369916002344) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 927833887450071080) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 1153049062921994344) (lf 1728663) (lf 1728663)) (node (lf 111830139851395719213236274) (lf 9002857878166480322602) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 87421577519247) (lf 139651063988288) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216672799) (lf 116553870213172) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 9445804897225986129928) (lf 1827023) (lf 1827023)) (node (lf 115457138711704186634616894) (lf 8707709977384637136946) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727649128457) (lf 1080947480969248792) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614601) (lf 1080973869248479296) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 9445669795834234535956) (lf 62129453998121) (lf 62129453998121)) (lf 3162419))) (node (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (node (lf 63225878470707) (lf 8855256897381701435422) (lf 63225878470707) (lf 63225878470707)) (node (lf 101553901350691461298487368) (lf 950362886474530852) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 70926084202601) (lf 6567833615037838524454) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1237015) (lf 100066497314868) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 9371954888128416448552) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777877) (lf 8707601867903835865096) (lf 1777877) (lf 1777877)) (node (lf 8523800691) (lf 8781713122063677227050) (lf 8523800691) (lf 8523800691))) (node (node (lf 794689) (lf 123158389555296) (lf 794689) (lf 794689)) (node (lf 70922862567481) (lf 131949717749812) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990885) (lf 8707709957593427836942) (lf 1990885) (lf 1990885)) (node (lf 70927023841377) (lf 1153035862406725688) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1044931881915941000) (lf 9371783742546483036184) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302231115) (lf 116556554731584) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 7674611236765148987428) (lf 16175145129) (lf 16175145129)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 34637904994347) (lf 8855364980474223640600) (lf 34637904994347) (lf 34637904994347)) (node (lf 14832771277) (lf 8855392030659290234956) (lf 14832771277) (lf 14832771277)) (node (lf 8389533805) (lf 7674647265562168016932) (lf 8389533805) (lf 8389533805))) (node (node (lf 13691338884) (lf 89620398735384) (lf 13691338884) (lf 13691338884)) (node (lf 33538930286613) (lf 9371864810638310735902) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 1062965521945559082) (lf 1728659) (lf 1728659)) (node (lf 111225898279994892218925104) (lf 8707718977986822127654) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 84122707067016) (lf 927848737836482614) (lf 84122707067016) (lf 84122707067016)) (node (lf 68723839311931) (lf 123151745286190) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 8560081958509419560968) (lf 1810587) (lf 1810587)) (node (lf 140753999134936) (lf 9002857881465015205936) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 88859811120685952419553314) (lf 756688303369289752) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377247941) (lf 8855392018564662329398) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 7010528441314304147476) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 8781713131959281877052) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3162467) (lf 1351813) (lf 1351813)) (node (lf 91276186993368266130636814) (lf 8855193846986918133790) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 113813078204559) (lf 1144030862041382996) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 8560136017098110894116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288457225) (lf 107212987432990) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407855654) (lf 1008898681950552104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680007) (lf 116011093688376) (lf 680007) (lf 680007)) (node (lf 141303419314353) (lf 8707664936990316838954) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627475) (lf 113262784528448) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956087) (lf 139646433460270) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369933) (lf 7674701293364533772296) (lf 8389369933) (lf 8389369933)) (node (lf 70926889558077) (lf 9003074054247129382960) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 57727649128487) (lf 1008889885857529880) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 7822338323837052616762) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 846758097833099284) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8781713142954398154832) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 4362477609) (lf 954849988058710046) (lf 4362477609) (lf 4362477609)) (node (lf 6510223439) (lf 950356287928270862) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452495) (lf 8781587017975575740452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 10939269166) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 92367298756648) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023623) (lf 6272559592575707807752) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 9002866885365735079978) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459926) (lf 1008918477656555596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551866527) (lf 139646432968756) (lf 140200551866527) (lf 140200551866527)) (node (lf 8657838161) (lf 6936723447322287325198) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985967) (lf 8707718984583891894322) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 128104447402149) (lf 7527091320773662916632) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 954875276826345536) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 6494001601647080685604) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522871))) (node (node (node (lf 900803497552822404) (lf 3473789) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 837769598262853778) (lf 8264979101420431556638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573321) (lf 1062972118612672548) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084202545) (lf 8707655927592038826022) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10268893331) (lf 109962102112308) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 100059182432302) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272217) (lf 6936723444023752441864) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 801737494453698608) (lf 2023655) (lf 2023655))) (node (node (lf 417827) (lf 131954482577520) (lf 417827) (lf 417827)) (node (lf 8657575993) (lf 8855274924974350483510) (lf 8657575993) (lf 8657575993)) (node (lf 1990887) (lf 6272631656766815633428) (lf 1990887) (lf 1990887)) (node (lf 70927023611969) (lf 8707718990081450033212) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 102266058326154) (lf 954846689523925016) (lf 102266058326154) (lf 102266058326154)) (node (lf 13758980235) (lf 1144037459110920256) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 9002776810074652622884) (lf 1925227) (lf 1925227)) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 4094042155) (lf 7600959361861928157208) (lf 4094042155) (lf 4094042155)) (node (lf 59928551710789) (lf 8265060189303468556360) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 7010555471708161441828) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171595) (lf 3408255) (lf 1171595) (lf 1171595)) (node (lf 33538930286643) (lf 927828389891932190) (lf 33538930286643) (lf 33538930286643)) (node (lf 132506252353741) (lf 1004406082137194534) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084186193) (lf 846767993437749286) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12282159251) (lf 123151745187875) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 837769590141796398) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 6936741458422261956616) (lf 1007709) (lf 1007709)) (node (lf 17114783927) (lf 855780690384846896) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 6715326495137909162008) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 954863182198341686) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 7010501419716539875348) (lf 1925283) (lf 1925283)) (node (lf 17249067249) (lf 8560172059089269456956) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 9371900836136794882072) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 9371954907919625748556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 846766893926121508) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301985295) (lf 1080953530968047640) (lf 5301985295) (lf 5301985295)) (node (lf 33538661720085) (lf 8855392005370522796062) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 116010288349232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 6936768498711723900970) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118757524668552) (lf 102265520652346) (lf 118757524668552) (lf 118757524668552)) (node (lf 68723839311925) (lf 1144024264971190318) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056403) (lf 846751500763332616) (lf 2056403) (lf 2056403)) (node (lf 8523849851) (lf 8560172052492199690288) (lf 8523849851) (lf 8523849851))) (node (node (lf 1035927981128999074) (lf 7527028270378879615000) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670172895966150788) (lf 9372026953419035902006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 792714902036152340) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 8781532989073698357310) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3228009) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 86865713938462) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297806) (lf 950352988990685192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 7674701308757696561188) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 401417) (lf 1080971123556745246) (lf 401417) (lf 401417)) (node (lf 1107989974220161174) (lf 1008898681950601256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 1071972722408276028) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 1153014971685601322) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1548437) (lf 123151745310784) (lf 1548437) (lf 1548437)) (node (lf 34638576148511) (lf 102258876825652) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810645) (lf 8560226073697495678984) (lf 1810645) (lf 1810645)) (node (lf 114852675792889672658288700) (lf 855781789896474674) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26940786647049) (lf 837753097467363352) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745221) (lf 1008908579434659898) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 1153002877057695764) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 9445795942803289505896) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2751668233) (lf 3178869) (lf 2751668233) (lf 2751668233)) (node (lf 16107577512) (lf 6863008537417445982238) (lf 16107577512) (lf 16107577512)) (node (lf 62128917192781) (lf 1153037513016737812) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341966) (lf 8781713118765142343716) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10268876947) (lf 116561319460910) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399019) (lf 8265060171711282511912) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385289) (lf 6272631650169745866760) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 9445615764733333897258) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6509813785) (lf 1144027565989544014) (lf 6509813785) (lf 6509813785)) (node (lf 139650796044446) (lf 1008919572671742004) (lf 139650796044446) (lf 139650796044446)) (node (lf 1153045214564942040) (lf 7674638246268285353998) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099734106334) (lf 936852081955274808) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104984289445) (lf 9371765728147973521432) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 954876376337989696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 7674593222366639472676) (lf 15638257865) (lf 15638257865)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 7315365931) (lf 7600977376260437671960) (lf 7315365931) (lf 7315365931)) (node (lf 12249124504285802504266) (lf 8855446071655795523656) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943819) (lf 8707655926492527198244) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 33538661834789) (lf 86869740617758) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080987069898670284) (lf 116009885696042) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 70926084153393) (lf 7231970444888118886438) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1253401) (lf 131954482479156) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 102258876825646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007691) (lf 8707628889501600137224) (lf 1007691) (lf 1007691)) (node (lf 17249001705) (lf 1153018270220484656) (lf 17249001705) (lf 17249001705))) (node (node (lf 125355601207458) (lf 7526983234382605828120) (lf 125355601207458) (lf 125355601207458)) (node (lf 97926681079912863791333380) (lf 1144014369366474806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 9445471637450629873684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 8560226102284798001212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 1080947481775046680) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 8855446074954330406990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957302051020) (lf 1062939679261130788) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 86871016292486) (lf 1144021517937393688) (lf 86871016292486) (lf 86871016292486)) (node (lf 93091568025198314593337364) (lf 9371954882630858309662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 950373882396278832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 8560081977201117233194) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 1144016570873266234) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 113258019799086) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1098953083654176776) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 8707800048277673082928) (lf 17114816755) (lf 17114816755))) (node (node (lf 1384489) (lf 756688308603781144) (lf 1384489) (lf 1384489)) (node (lf 5302181895) (lf 927843783054721082) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 801722101290909716) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 9445669822222513602628) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 1080950779504082974) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523156041) (lf 936823494854443016) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361574202983892762670) (lf 9002866882067200196644) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1225023082331226120) (lf 1144021518340046878) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 35737953558581) (lf 837761893963087912) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777815) (lf 1153044112770859068) (lf 1777815) (lf 1777815)) (node (lf 1990771) (lf 8560136020396645777450) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 10939760704) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 109955995140148) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 9445669789237164769288) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 1098976173398360114) (lf 2089087) (lf 2089087))) (node (node (lf 57727112224777) (lf 927825091356950552) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 927851479636181056) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 9002857866071852417044) (lf 15503777959) (lf 15503777959)) (lf 3440943))) (node (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (node (lf 16107577512) (lf 7600878300367170224158) (lf 16107577512) (lf 16107577512)) (node (lf 6510223433) (lf 950356289404665892) (lf 6510223433) (lf 6510223433)) (node (lf 70926084202605) (lf 6494019617145101828134) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108257235077) (lf 10939760686) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558541550600218) (lf 8265096200508301541416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 7231862342004387381256) (lf 5973286937) (lf 5973286937)) (node (lf 16443547861) (lf 9445669807928862441514) (lf 16443547861) (lf 16443547861))) (node (node (lf 532505) (lf 1080987066810892384) (lf 532505) (lf 532505)) (node (lf 4362592313) (lf 1080987063388209204) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 7231970431693979353102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 1098981670956531768) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1044931881915957412) (lf 8264979098121896673304) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8560262142083443769480) (lf 1144027563506122816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 765702100364902436) (lf 15638241481) (lf 15638241481)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 7315365925) (lf 918817895189413912) (lf 7315365925) (lf 7315365925)) (node (lf 13758980293) (lf 7822347340931912024140) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023324234301610) (lf 801730897383931940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 89620398637080) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 7822338308443889827870) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 950367284923760682) (lf 1745107) (lf 1745107)) (node (lf 111225898279995991999184944) (lf 8781496947082539794470) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3825410057) (lf 139651063988276) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 112155286831150) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 6936768480020026228744) (lf 1810643) (lf 1810643)) (node (lf 17248887001) (lf 8560136023695180660784) (lf 17248887001) (lf 17248887001))) (node (node (lf 1368103) (lf 8855148807692109463576) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 8855355989767643299894) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 6567806583544469602324) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 8707908141265799938108) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 34637770711055) (lf 756691603112132638) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 8855446078252865290324) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856929871) (lf 7010609514903689986084) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113260302033030) (lf 878301993499017246) (lf 113260302033030) (lf 113260302033030)) (node (lf 31339772698647) (lf 92363272077352) (lf 31339772698647) (lf 31339772698647)) (node (lf 729159) (lf 1062965522348212272) (lf 729159) (lf 729159)) (node (lf 141303419347121) (lf 9445525692740786323498) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671579283) (lf 112163272884288) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 1144037459110920238) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 8707709954294892953608) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 8781695110963702595632) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727112241189) (lf 900803493190025240) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 102262903406650) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 8707664924895688933396) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 8707908152260916215888) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 532529) (lf 900806791724957726) (lf 532529) (lf 532529)) (node (lf 53331750412361) (lf 1153044109281198088) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 8781532974780047196196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 900812295390167080) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 954855485616947240) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 1153051261139943532) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 9445579735936314867754) (lf 16577896691) (lf 16577896691))) (node (node (lf 105014032031887) (lf 1008916278633300040) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216607263) (lf 123151745286196) (lf 69823216607263) (lf 69823216607263)) (node (lf 2089183) (lf 6272631653468280750094) (lf 2089183) (lf 2089183)) (node (lf 115457138711704186097745982) (lf 8781496953679609561138) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57728185999369) (lf 83571205636120) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 109959484866624) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 9445795896623801139220) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506485))) (node (node (node (lf 110511187370117) (lf 3391869) (lf 110511187370117) (lf 110511187370117)) (node (lf 92484965266054652776169490) (lf 819742001921966110) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858317001) (lf 1004406082002976804) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 792724797640802342) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691192343) (lf 107214597963828) (lf 3691192343) (lf 3691192343)) (node (lf 138001528627387) (lf 1080956277868068904) (lf 138001528627387) (lf 138001528627387)) (node (lf 14564368537) (lf 8781388844198808289288) (lf 14564368537) (lf 14564368537)) (node (lf 8523800631) (lf 9003074050948594499626) (lf 8523800631) (lf 8523800631))) (node (node (lf 303139) (lf 1144037461594194016) (lf 303139) (lf 303139)) (node (lf 4362575921) (lf 139646433460276) (lf 4362575921) (lf 4362575921)) (node (lf 1876163) (lf 8781496933888400261134) (lf 1876163) (lf 1876163)) (node (lf 70927023841345) (lf 1099008059235991608) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1400875) (lf 900803493190172696) (lf 1400875) (lf 1400875)) (node (lf 7181295691) (lf 1144030862041055296) (lf 7181295691) (lf 7181295691)) (node (lf 132506789159081) (lf 8560054952304818077732) (lf 132506789159081) (lf 132506789159081)) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 26941189349391) (lf 927825094444171288) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906513101) (lf 954875279510765644) (lf 15906513101) (lf 15906513101)) (node (lf 7584194637) (lf 8707664933691781955620) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 107212584779800) (lf 1171471) (lf 1171471)) (node (lf 64325524332597) (lf 8265069173412979130398) (lf 64325524332597) (lf 64325524332597)) (node (lf 1744981) (lf 1062972119015325738) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 9445615762534310641702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972861642219094152) (lf 1008906383028650038) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124085) (lf 131948912050222) (lf 4094124085) (lf 4094124085)) (node (lf 1827019) (lf 8707655911099364409352) (lf 1827019) (lf 1827019)) (node (lf 135256306680024) (lf 9445579739234849751088) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 88859811084653856798556166) (lf 756688303771942936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 8855446061760190873654) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 8707628896098669903892) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 9003074060844199149628) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1613957) (lf 3195235) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122137102) (lf 9371702681051725103134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 1080987064193646688) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856700463) (lf 8707709969688055742500) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5435940873) (lf 927848736225869854) (lf 5435940873) (lf 5435940873)) (node (lf 93696104730989123407855638) (lf 1080956277062221864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974919) (lf 122609505796152) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 9445534699940041080874) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627467) (lf 116559171977280) (lf 12550627467) (lf 12550627467)) (node (lf 35738356146207) (lf 100059853537332) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101305045) (lf 7674728314962298044424) (lf 15101305045) (lf 15101305045)) (node (lf 70926889361469) (lf 9445795912016963928112) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 31338833174537) (lf 1080947480969199640) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 8265060181606887161914) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 855765297222058004) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 9445795929609149972560) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446953) (lf 1008893184392462366) (lf 62126769446953) (lf 62126769446953)) (node (lf 7583965263) (lf 1062972117136277518) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017742) (lf 9445669804630327558180) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182836929063844724740) (lf 4496818222) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638497305) (lf 1144006672785080360) (lf 31339638497305) (lf 31339638497305)) (node (lf 1630359) (lf 7674512142180183867400) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 9445588743135569625130) (lf 16846315699) (lf 16846315699))) (node (node (lf 999903581552459918) (lf 1008918479804039244) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551833759) (lf 1008916274136809524) (lf 140200551833759) (lf 140200551833759)) (node (lf 106390194929471084095537232) (lf 6494019603950962294798) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304358985919) (lf 9445795913116475555890) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 97318121824393) (lf 7600878297068635340824) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 1008918473160097856) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960348811304) (lf 747687701855387684) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3178809))) (node (node (node (lf 900812293645844612) (lf 3506557) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089973376620322978) (lf 8855274911780210950174) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 1098994318561935396) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 9002803832771928522790) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671562903) (lf 112161125400628) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393259) (lf 4295393326) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777865) (lf 7674593206973476683784) (lf 1777865) (lf 1777865)) (node (lf 2023607) (lf 6936777509209513541680) (lf 2023607) (lf 2023607))) (node (node (lf 1351843) (lf 1144046259834699888) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 9371783759039157452854) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892547) (lf 6493992585651732906004) (lf 1892547) (lf 1892547)) (node (lf 70926889525345) (lf 8781505966376422457404) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 128654337392778) (lf 1008889885857677336) (lf 128654337392778) (lf 128654337392778)) (node (lf 15772278987) (lf 131949717749824) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 9445498667844487168036) (lf 7449976939) (lf 7449976939)) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p27532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc8118755205f21dc43c8886a05b03fc0904817902e21da815c6fb0aae178c2c787310ca21d9a814c10302411ece41c87b2a04f22143f650238eee40863938746a03f03fc7ec46338aa618ca807c4f50e393fb6279854709613f46045900e9a531ccc691c7070ed1173e37e85ce8407080c691802f1a5233c27e7c1831f9d34a61448d289f9f022c1004d4b8b8e352a69ec5ad0c61337e33a85d8812b02542984203830a337c1018fec8fc706143f14cdf99be00bc678830105e2342c1058d3299bf34f40178cf119be34cc1058fcf1a15337e694802f19e2051c7e8811d19be0dbc15089c89f9f3f3c0c2802f19e20be40458d33042e3524806c60b03fd3fc627f84e29f9f3f3c7f6c32d1a653f3e0c282029a9b160c3154d4b80ba06b2101c02f040633c26a3c103061d350e28186fb0e3d1b4e0c286d29a7f171c0f086e899ff016c271427d81ae061413e4c538a7e12ca628c4ff0bf21c7a627c08b013921b60c286db05011fee41787fa90d71b443db48698aea160c3184867883210942984849882e14c2101c20b042e342c6a4808b0405211e1da80228ff306142bd8583035a004c14247e3802200640d6857d05091f8627984e28b9f173c27147d580863fc2391c087015d1c6e38d84cd0e451f1e4368846827f1814315413d827e04f401147c180ba07fc2bd81ac8f5f182c315427982f20acc13c47a78b6218aa3cbc09103fd1e4e0ac80ae805f00bc68d80e30b6235241048d0b0ae605fc81047918cf217621d3c38308460e9a3c7c8710fa91d062d8819382fe064a39ec383074d1bae2e085fa8dd301740d4418f82fe063a369c0d7202d1b4643887c08bfb05fc2da803d0325038607087c08b930e1402f84410b920ef22eec6070c1214c2070c78f10861762017c17f1a523f3c66f802f054a03821f8c8730f8d00be01783c783b206320c8c1d902fe0f040c885710ae6407a1e0c007001206a42bd81fe831b05fc01e818c81c335342da80e0832b05fc0ca402f805e3534171c5b501c705fc070c03d032900be67f817f01c200bc6a381e70dd100be3698d23056234a415a8d3d078234cc01787410e7a35246a786b704d500be69481c10b7a16547e78cdf01c617741df82e30dd6219c3c787c1005d0f060bf900c805f34a42ca8fcf19be07042de80e30bba0efc17186eb10d61e4c3fc85d905720adc15a86e318a6313c1f8864f1a7e0e0401783c707820e4c26288290f2e204c44485fd0c3e3522327c383008a16dc1d145fd909e20f433585bd0b2a05e462985b10c5a17f4302860b0ade352c6858d430da219d43d787550c9e0fd421743f19f9e337c20283f11a7e0e04017839287e33f3c6288383008a16dc1d2854509ea12ca171c49f094234fc133c383008a16dc1d240e38b2a3f3c66f817f108a1e4443486eb0942099a070ccff1f9e337c07081af03ce351c2ca85bd01c6127c2508d3f070601142db83a5077e177442487930fc60b8a071ccff02fe038c133cd3f008a3fb2071c0e103ce351c2de8595035e05e47e78cdf005e099c33585d9108621143c787910f821e9c1f8800301c5099e7e78cdf005e0e241c080e103ce351c2de8595035e05e4133878f0f82067417187e10fc61e443c987f710d221241c886eb20461762171c2e31a51408e811861d1a91408e2d8862b0c0a182c6a14267870216543fa884310ce0e4c2ec86eb080a099a070cfcf19be34a48098d3f0702167c01784a10fbe351c2de81c120461bac07087c10f1e1fd442183930bb2101433582678c3618bc6a440e19a5207042de817919be0fc400182670cd6176442287910f4e3f440705023838216f44348791108a176433582668fbf05fc374c5ab031d1b4e0bc8fcf19be34a406986d3056609ec3ea878f10ce1f7c8098d3f0b3e128437447df9a520acc0bc86d31f9e337c069827b0faa1e3c3ef81af05c73f441714fcf82fe01047e78d490b6206527e7cfcf2046342a812c4f70249408e0a3820f1a653f3e0bf8fcf2043022c0ff501f835200440ff501d899e0b2a80dc4f32033151c25950178db60a0a80ac17f0319404e0bf80450b6e0642808c615012e0802807c61103fd4036178827d04fe002c2ba81948c6714fc27885648c5f18bc2b986328f5f05ec028822d033d02de26287af10de20a205ac0b5002202da805c04d0b7a067a804c0970a61080e30582029a8740241178d4b0786350a804cd0b07863422803c6c104d94016131824d137d400e2a9849709e2138a800c55309f61e2c2b34fff8aa611e41fc84449ffb04bc0ad44498aaa11227fdc301050a160c1014ff98c2607fa7fbc3131feb1cdc39a858e9fe704e401143f18b7a06821f5c3f109960faa7f8c383095a16cc1d34fef82fe3fb62db81948c1f183c30685309fd714040914fe9826204cc0114fe78a0204927f2c8330bc321e440f45df8bc215ac2ef481790f220ca3ccc799102d3f8e2aa83b107f211dc2224449876211227f0c7330ed53f7e1fc842699f333e468a81c11a39199e30882028ccb199c2bd8664861f140c092412783fa07fc09a86130c2a14c208ec127099e0472186c30f0a5e0c327eec5bb0c0619327edc105026e058a7ecc13b02b93f5e26e84cd00f20fb27eac6770ce23e5a7e9c12f02b93f4666f81131a510236044808d0a613f3e2c38573008206527e6c0d70501) (ReplayFast.packedGroup 6 0x11fc86c50ff8a8613e42b250fd82163ff287dc40f0a1e1d0a87cc53b01ba1b9c25350f789e61bbc1cc905ca1eb1c1c1af876ea1e717e42f883a2a1e3014c03e50ef86ba43b639987688107016c04150eb8c7a1d5a874c3ed21cf137439050e58a1e1d4a871c08d013921562788854a1c3163c86fc3ff0ca6110a86ec8150861436e01a807c887f00cc04e801100f9100e307843f080543661d88444a1af026401150d580720e82869c5ad0e3d43462d6862aa19f0fec298410d89f61e2c2b44107821a041a866cfe50945202e4058822a19710cc83987568f331e6443050c9820a008a863c7270ea943160ad813b06c5430e30d8698a18316cc1d150bf87f2110a852c4fb210b150c2b25067820a036282dc60f0cc50016002882ca05716a41d1500b87ea10b27fdc6ff03593fbe31e83530eb122162fc83ea90f31bfc38f487387620f9a438c035007212c2437c10d10cb01642714863873a417242fc4dd07cd215629f8562820f041c01141278306049a429c6f72109213e3c3902a909b00f47f74841830a3fea41cc2ab21491fce23f90668f83156482d455f83061f021e0c6070c5509ee0e1900a84ef060c1e0419b82f2066a0bec17d04f507ee0be8276833f05e40cf419d82f206720bdc17b03f50e3e1c0838e87230e041c8439387020e4a217c54d085d129e24984a68947124c25144a9892612a22a5c54b0abd1d562a7875482a715440a947578a9e1d5a3a9c54f0ea51d6e2a7875a886b153421a44338a9a10ca216c54d085910c62a68430831705dc0c547e98fe61fa2289c8390a251e8e41c87a2900b20e4402482b90e620aa3fbc8730fed1ee643987b89017217c40547a190be1e8236ac86f0da9131643784c4907b21e441e482990f220a2404c87910111f2643c87c88fcb22143f247cb910a1f2a3f5c7eb10a920be3f5884c8ffb1fac3fe481b905e206a3cdc82f0f351ea642987a88adf21c42b7483f90e2213a36ac8650da920f643186d48adf20f42b7482d908215ba415c83f0add144e4168512905320ac28944c590521312413c827098942f62de81a182f20682236c54b08d942ee1808fcf0b0607f400c8282895f13cc2a284aea17304bc85bc0ff02b91d662a78758a127140c8494fed892e3fb26a5c1811a951e5e0c187968dd306043744fd183063f427fec5591ff9405e0c290169ff3060c7fc4fe18aae3f82333c1830ccd0e961c183a481b3127406c41ab830206aa0d6c181035907f60c181fc8acb154c2b245638aa6158a0d4c1810351069e0c081a6834b06040d244b5892e12d2258c4970961100e1c3840287430e0c1d043a387060e8a222c555088915a62a98568877b0e141de4201830608020ffc18303fd111e2aa844688871554221444b8aaa112a3b7c5570edd1d9e2ab87668ed7155c3b54cf1805e33c2141c18505050a160c2828485030614140427f830a09fa7e6c1851f9905862ac816082b715640ad415d8ab205723b4c5570ed11db62ab876ca13713e484d4d3f830234fa808c18320213f6e2ac8fdaa16b008c81d80fd023d159e2a984fb0acd058e2ac81629fa715647e950b38a360532858c01301e5057e2ac815ea15b155c85650af806601ea856c10b06be3f4a855c71f2153138409050a78aaa0ec427150a5854a0ab4713509d87ae138a84dc5532135216e2a984ff0f164272401c85b1005428e43f880d90722032850c82510fd427e0cc8e9aa13b12242b4509b8a82120c2b250998a8211e4213501f8aa6407a84bd02706fd220e442854f11061d5284ac72d0a9e0d2437b8754a1271bfc3904d238ab20d7c69147ff901e1ffa252c493094942462a98566879f0eac1e7485b90de216a3cac6fb0e390016002882f0f2934a62ab8d28a0cf0ec48334825907220923d2c7f30f49203e442880ea01b060c806508586a64212847d04510ad1b8638c86e12055423625d84b9058112be24b84ae90bb217c42e508b899e138438e508986ba155c80f50878ab2407a7ecc5591fb133e673d81d719f11f4e3f987d2a10b0664160444988fe11223e8c85f0fa1420e43b87eea1030fe4298507f86421d1a83ec0ed020613dc09050338ab240ca694c35b1a51406e24b901a8fcf21e43f3507b89260e2c25150798e4e40fa83bc03301391f6644287d8a083151c82050758e021c142c75019892e40623f8c7f30fe141ce445881590be2052838c55906ba3f62829c54f06ae414a236c4eb08da157a837c49b0a6141b60468022a073154c27d903898a7125c62947b58fe61ed2835c2bf0fb721bc3ed47ab90de1eaa834c6fd0df2163a813d0271105419e32c8442a0cb1cc4397858e8dc3126c39786e0a0c708d478d50618aae1ccc1ae876e8967125c25944af872a12ba82fc5a50c55417624b84ae906f20e441b505b8212020e1da84e2810302040038082a05717ac81550598e520c743a3505784e63d4a82ac6510caa163a829c63d0ead414604380532075413e2819028a09b140c090504b8a8605323eec7f30fb9408e1939022a09313fc2f98720a08f20c4822c8851105410e2a786f7067a1d52820c0ed029940fe2a786f706aa1d5281ec6f7067a40c281dc0eb01ce008a81cc5430acd21de43c8876904320843a3886f10f50abe13982ae903f207c43c8800a06f140c816503590de2082819c35902163f62818c54f0e4e)) (q (ReplayFast.packedGroup 6 0x141c3a6524d8c3a1a62649c16914c931c6048917898db31c49268c93042231b2926c207249931c66558c710416322a925c00718fb004404e48f1a49623c41088217197123c6638821518f90e9e01f85af074d02e62aa8559000e002405c48ef91de23c42c7416797f62a3c0b38a0299b3336466782171905494e045900ca4a306140c18312993f327c649820d1989327e1058217193d09ee0bc827aa49f015c03d51b5a36a1762926c20518ed492e6628cab042631da920d2410315492604581fca48f171c0d352458bea1e32921c5ab03d200dc0c9523783c648da920c79b0f7948fe0f586bf04dd3116622877d187d48f62e381aaa477482c5485239869e2de291bc5c7246b015c0d552339642300c3238beca4632fec0b58a8e965f18ec597522f8b96069a916c05d034948ae1ab8bb8a4532cec3ba87731665489e0528b18a44b0d0c1aa8b089fbb10ac7ee52238f061ddc59b5221963a1dd45914c8798ee32ac0d88c86a43f00d403f521d80ae06a290dc0570349486602b92178b8e06a290ac63d0c762aea55fcabf0c8e2baa435c86b23f9484e2758bd0a4230d0c19e833714cd483e1aa834914f5483602691faa4170d1c5dc52098b9606a2903c2b5033948163c2877b0f02310a901c04d034147c62aa8559010e47c2900c67923ff16ec2ed51fd80a208ec8fd483d80ae008a413c83d104d47ee2df819ea3f328dc0b58ad8a3ef021c05851f58122199a8f9c5db105e1f128f8c053016147be2e586e88987140c39042bd853a0a8472142bb857a130c15d51ed8c161e5a6d7d1ed1b5e0a9c70b51ed85220a3c6c14f498c8e1d5a70ec3ab08ae10ba4adc16702da27f24acc95b12b2008a162c4e10ece1da42e582c5035936d66da8dc11c560a547a44e0185420a2c7004db5a3da36d41508e1ca3db0a241458d889e973d2c150828b1c3d3d2e71782951e95195e32b83b7088547ae1ef85a900720e92405c4e7101547a62d285ad0e31479e27584570a95479627591e38a6e152a257c9f7095e27e28b3c72d22cd4786445888d102a20dc21684b70a95477e07684b0906b217441a51aba3563b3c71e82051e2d46ae8d58207042237da8d5ce0d04163aba8c5c11100d93996779820b1cc93eae0db81bd1c09381e7038fab1c96085471b4fab8422084c7be4e079c0e3c8410b8f109e8711e42b14f03a31605c48d54e139e063c3c146828b05123d0c6d691971c2937f66fe8e690412384a76fc2971bb1394676f8f23040a082472891b91f553af60f290149d473a8c75e8f01040a387a75ec209041a3802751cebd1d46084c6f651dda3ba477c71182a51b01477e15182a11b7147767a78daf055a385a8edc5b1031d44d62e59134a3b314fc2789090a3af11a42398a14a3ab17dc8c051d38a6a119c2a551d1815a02ac01151cf8082011425851cd8afe161433151cb8a8e41728e4c61d0c3e2d928e3c4f323014716287842ca38717dc1f751c189e60fba8dfc03b007e12c28dec32316e14426188910906193fce2d281f082c346a40b0815f02123fca83ad0750ed946ee2a38fd3235204bc267810902be12c4043803f004546e601e918ca36f021c05951b5905e1efa8d9c12f0a9205328d8c52b084d46be09d815ea35b133c26f83eca35705ac4c451a9826e04140ae51a785260afa833c13720cd4696097814ca34710ec24751a187ea10c2864c1092191467e01990f0a33b1ca430d8748901714e41c5880a8faf188c3a442af8fae0aba8cdc2050426084476851998416083478c50b1800e42c28cbc041208f16d40ca45c58eb2411c2a545c38b8a170c27151958a66129a8c9c4e509d2139c50451918416084475b518f8dee220e441854aa31b16c40ca518b94fa05944f75189871612928c3d0a12041461636d8fcca30700ec07947dd8fba223a3ebc8250fad04660348118855f0c84157506b8dee41ac4445181876211fc1f74fed80f2040c7f3439b873603c47f64883910620c28bfc00900f945f6128863d0d35157e048855ea2f717e424851798c2207fa8bbc72d069a1d528bac08b03fd45ce23d8446a2e3015c857516f8032002c04e516d870e14c28b5c659088545a6373907ea2cf0d348755165a0ca1d9a83fc72920fd20b641687fb071d458e2fc8720a2c31524298515f89fa45528aec65d0cb6163a8adc5af0745456609c80ab02b5455e31d8727208a44643ab809f065e0582886c633221a0f6c08e51558a864242405c4a3101610428a9c0f920f21bdc26288888fd30bb43f488809ad7028c6b55151820201fa8a7c7330edd45361d88442a297040c092514980de040408f514780de04048945145807e0e828a1c503215244ea8a0c03f227f16cc1d2513d8756402a89dc503227317d439051378bea1c6a89ac05d035944ce2a48fe902993f7e23d8fdea2631e1c37d8720a25f1bec3b3512d8dee431a895c5f10b1d44a628181228b6f16dc39e512781fe3ff2892c4e10249448e07f8124a24317cc1f7511f815602b481d511d8a1e103a85ac1012169446e1d8848ea233411440787270c761d4c25f84328c5b1814316511780ae07ba88ac35f02b9444e24b8531096200fc20b90e2a22320544458758a21f03dc1698118a21b12c4885c03f0745442636f8fcca20f128c8508742a20b202420850dda1ba222a881c0ad1ff94406043809ca1b3) (ReplayFast.packedGroup 6 0x41ba8b5c3f908f645aa836c4d5020241b299cc3b709c5478629a91e0a66f03b408e5125899a449299ac35716391c063808768a4a304d4928520ba472482c5c75255805216740c54b078a0a10b2021c04324a90cee19d8b06a6671fac3e250c1896243042594b7f86862dfa4d4c1bb241926764ce80a913514cc60209282a65f0eac22783cc835701740d5532d8b5e16b482e532b86962c8a994c57b0c554c9e29d8820a64b161c315531d86564c72991c3230e914bfe29d92fe99ff017c67f532180a6008a0bdc23502f54c7e20d9144858f0d9c1634b07867e2c1a1cec39d096949e6404887724f1121e2a084870ac94c7630e8744a6030174057440b88164c043a1513d889e44f298dc13520814c661ca91dea16342c486d531786322f1a98ac4d10a614c4e127837ea62311e42b2530f84b24932986c85d10f948e61aa9238a6070fd4981530b96661964596530987162e6a983c87102451f5e29e83290fad4c1627c847d0ac54c0e22a842e98a713c46294847870a211a970c4f1237e4b82207c46b0c3e103a980c3890dc649c297fc0dd10414bf61028e44a5f71c9c3948bb8a0134024093528b87ea4a2a97cc34306762e8a97bc25904862cca12fd2f71666097c55e52f7848e093c57852f586860cfc59b52f3867e0cec58543bb87761742099c1330a614bc67b782a71c6536be6d78e271e8a0a546de47e98fd241fa977c1ad076e172c225526f8b1216141c3926ea5db0e1c200903aa5d707b46a581f4a4d715fc1c28585070e49aa974c00701394b9e22586a908894b960438cbaa547140403f4cbb80a602ba641cc8318d20a5465d45b784b64a8a022c0450b6d1ce62b985750e714b8e06b8282834b06940d3806180c2173a970c4f118a643048e252df87b621c41d152dd828214c296dc2111cd510463058200881b103428284109a5b3384696502b899a133c16443d987b240aa96cc1350e660c4296bc4370a6126ee2d786090c5126de4db928113754b563948820a5a7133426782c6a5a30ed403983eca59f0fd4966c0a5085d4b2e029807a99c3044c08b8ce0a5933d2c6e18d8b1b6f0a246db52c7899214c2962c5ad0b5e12d2696cdc3022234b2961c32313dd47861fa84510c8e47843ac52c1876a0fba95fc4f323a94af6311832b0e894a0e2da8192a037151c80d9282a5773b5c75b82111bfd4ae62a38530a56f3af472252b58aaa0ec43f05117a22e07d2959c1f91dad4076266901ca22f445c03e52b18c46103a06ac12f1fa6057c04380d4a2370fb488d83eaa55f1c9c44152ab80ae01fa866c461071643342a550fb90ee202429e862321f54a0e32784b4a4fb13dc94142ef83f20bba5bfc33b066a2dfa908d21124fa2a02841c37f21061d123ccc63f25561e6434c52ad88d618fc955879921854aae31f91a0a553001c00480aea54f215c42c904510121d5488ec50722394a9607480f100454a8e235861f08221a74430c80d10c14a868c1814c9ac7383c36a8eb09ab735d46ad820b1ac54a7e1c2849909c54a7630f8698a537477c27b90c1250542d626790b49bfb37f494d8213040a3bda94dcf3d041a3ad206cc0fd01b14a66263929789aa0482854c4cd21513c1e0c2818105910dee269849b05060b221bbcf131e3a12846d4437186e20dcc1bd8f1e86e33c3c1bb8f7086df0dc41b9836f06f63c421b8c3711e0e0ddc7b1437186e20dac782527d866a49f2942c54709ee4a1294ac17516d54a4e0299291806601fa947c16902ea2a9252fc16902ea297a946c8870fce0bb2945c4930a7220a2492c925124640ea839c63b116f1d6483991a0916b22d445b8022a51323244658022a50f0404038811ea50b477c94185b3237e0e8a941c0ed20314a0627c847d0ac946260b48998821314e48c440d582120354011527d86620cdc53c499582d205d44ca519d8a7a467288cc7732231100e28c8402a41f0cf4907522586ae48927f7c6f71fdd4666082815a857b0a9415e46d5840a466224ac4950da949662ab927ca4af14cc92c52558b664952175c72705d545c60ef91709e8715047a142c580c20b1275ec0371d7944560859114a1f313a487c47f38aae1fca36ec6dd0b0615f433186df0edd471627892568ed718ec8e287568e031c14380906520aa1daa3f0c4970fc1100e0498402a4ff04ec0ad527d89320e1428186fb09c549ee18e919c9eef3bac79782071f2139a67348f77053e0aa47174f779ed63e7c1518e3e9cd33ddc734829b1f3d20863738821094d49e629e90faa4ef13d48e551df8a8e477a93ac88724e721dc810509987060e1c84c527189e214fc82e526f8e7214c27dccfb71e5a19cc7dc526da3ba37141448d8ca4d71984225526983ca064a8e6d1cd225d0c1e1838530a4cf499476182131d494996102820d1e15477e27b91dea4c704bc298526183ce1f7a718ce310f0a1dfc4a8858ea4bf13d492ec54709613db627a84b09eaf140c24c83850dfe040c2714f4d89fe458a718c58f12921e044ba4e218dfe1db2401c63d10063884718828f1ed9388614482871c81200e7108f4d05363d5a22cc20d1f9e3b021e7c459079e200c34e525b8f0e44ba316c62d0c52181c3b3525989ca152a861c46b218521ce23f8872a4af14fc2585255895a0e92175c77720850ba6175851105d144ae2f4912a8e9b096c92647458e8a))) (q (q (ReplayFast.packedGroup 6 0x299e29e92b086770ceca108a670666290aa10c33106722912a0fc10110c90cee19a833aa83b15c49944347961e291c1a38b08a837040c07f8360a833107c317506d81fa41b2a0bc6c104d54b5e0ab92d6a82b1e2c8af4ff18bf61bfc7f84fd5a82a3f547c7866d1f2150567c98f990d063e7236ad41523361b5475354159c0a38fc1048df0a8271a9c9fc41398272056a978c1cb037e37826dec773166920e66de883925e150461548e1685270a4c7a74f459e8a0a341518e189e8b389c14b8f448ca7194c8a6540f8a06458aa06c13505fe402293fc0ff24fd437632380a721ba1d4aa05c63b08be1c9c86188572017203c822900b097e1d4a06ac03b01a94c462a09310a81315c42e394078de21c7aa02c01925414a36139928d21294ffe043903aa1d71c9c87547e7910e222444787e70fb61fc417493ff0575500e691852f222910d625f8434a803150c80053ff84360dfa9fed0cf0b1d4fee03181a8a7f3213c397925a8fd31ca413983210fd14fde3c4915ea7eb13f484253f38a1a20c29f8c32727df0b3c1bf53ed86b242e29f5c10b1fa54fa608080711fcd4f9e7d08e4527cb083476b53e38c4e163a9f0c5a50e354f7e39387730ea54f76085815c905b0e0441652c58e660cb23b6c6fb0ed912ce96284b50966108c279910aa7b71d8433253d98b8e1ba29afd35f17f22ff43b98bfaa18b10241e2838e90d721ac0c54f59a18a0da2721cbd308b62fa2711c011001201fa6dcce231eb24f64154828f1b71388e9ed8e231c860a6470c4e2385220aac71153db9b0236141498d8ca7b33d646d882971b9d3d6615682a7052a3d6203dc011001201ea9ebc5a1055a00b40c553d58b32062a9e9c1b30315058e2978162a7a31ddc9b252d58a764b529e7c501279b40ec816518f8eea463a9e5d045101e18ec28681510ed51e6630d824f0f314f2602991b6a78f014c90f51518242454408e510da4fa477c2d980ed0a8e13dc886507388a641ca9e2d3c505420a547a853c59b8e0a246dd40d381a6037a9e1ca5f14aa05ac5ab53c193a605d44e4511ba766446c2484995932a262c0b589fea77f4efc9e08d8f052238929e0c2a7051e36ea9dfce451ba20a547ad53bd9a760f247c653bb87660fb29dcc01d001e02729dbc01b001a02729dac5b322154ece27f84fb09214ec61ff844a8033004c00c80b29f9719e43428fcaa75f18ec286536f86424dba9d6d013032616ac1f653ab812208029d4c1f503de015c0d653a786ba04ec8768fe109c231c40b153a590fe20dc92b53a396822c040cc8ac6a74302440fe427f8db609fa0a9c12d01f20d1c0a9539f8b2616f41e586830bb54e762cb827b27370e3c3fb87c2a717168c3dc87f72716062a09bc05300fa002405940d9810e01ec0118cbb026e0362903c1b9240d3dbe30982009e9f3dbc7118f5905363d3a7b7d39b1c860a247b7539b850e0a3c7195351823a049407584d509b604049a853998ab204bc8b6450d901e41142865397833208fa9cac4fb0ad1111e2218447077202ba9c9c5030e393db67b686f0a7230144112819e9c5b380c71681bd1bbd4e3e6c182991c65057e097815ea71b1bdc16050e58c263f3a39cc6d90e721bc273fc6f70efa220a3d9cdd91ef60a847364511892e126c378450d886610c425f90e48a1734a438382010c261d9a05bc0b70eaa222444684c50f6614340a940b78a22142c05b81529ceb1ccc3b34d93854e0aa41478d931cfe461473a538b81ba0e429c4c2010b060a0a9c3c3c9071d37169a68bd308e22fe26decdbd1b8a0aa46c1538589f61e2484853838df61e1c89d53818a7640c63738821097240c29bfc61503fd4df627d878922a94dee590877f163d246648c937982064c8e37f8f06a50f1dd45c6527b8bde179c8325211977218ec5da4c3da4221df43c18c3ca4232fd43ba8bf6982b30543ba878317b1218e37784f510c52dfe5bf9210a3331e0493d44038a5a100a8cac4e5232926ee2729322882b10544dd410989ce04223fcc501250d1f8e09b919885870b0c18087e30ff20802882c5392209444e2a39112a2af1dcc8ab51538a9e454a93dc53d24f51d6e25f875aa6ef1b6c37850e78996439a88ec65922390e968f58039074a16cc38f4c1597ae1df460a537585ba0b4c5c653738b6a1bc29adc32b26b54dc6373931ca6df14dc2728820a4e749cc419536da25607d29b5c2f105954da62d686f0873b411c1ce81948e6f1cd439b912b1fea1bf438f53678e860a7c3a453658e4e1d229b1c49d09360a029b0c037208d2c1619f834316091dae3ac84bf0ed51e563c38794a6bf4d7c601877f18014d7e3bc877517fd4d763ba8a0285b30b6442940a9956e02a456a535b8c3a1d229acc3571e914c5600b801d070a02bc222511d8aaa0fe423d9315217d17b6233911c8bcb17b42f25357807a313a9aac34b16f117962f2858ea2db12648b653538a6e1d22437c52910dd4d467f48530a69f11745e7534d88de11cc5ea534b9f3e3b541048f1ca6930c7c5db53478a6e40829a2c8170e914c8e29984a2a2e71ca430e9322a1030fe48b944b18aaa42021cfc39f09614d0e2aa83f908f6195c7ef86270c4a41ba9a0c41f0832110a99fc5db071e4cf63fb8844a53b096c94e533b87f211dc8a6439788f60fe432b85550762437c8378627072e3f7a837c58f1fea) (ReplayFast.packedGroup 6 0x191c393850d21ba1e7c40e83f507ee1294253859f0dca20b401580ce858310c481b80ed04962dac29d84bf096e130415b8b5f01fe2c0412680db21720cbc84490ad16962d0418e872908ae0dfc3f687ef0fb2178443b86fb16921b8c62893a30581115e16a8fe700f22b1a15cc24b08620adc5af903701fe3ff4580824d01da2dac47d8b67013e42e4197845716960ae42198811103221dc3e9823f16e214ec394905910461b8c5b986fb215a31449d142b98862092c85c832f01fe3ff404f88fb16ce40dc580845716960adc5af824d01da18d4323863f16e62dbc8568b4116e214045b58909121614ec18e82b910ee2d9482c42b98fde0dfc16a91310bf22b1a15bc24b086240dc07f8ffd160209340768b6b092623ec5b380db013e42e419783ab09ce116c22b8b4b16e20c74394882316e642b45a082b70c6a18fc5b782b90fde0dfc16a9383158d0ae65a5872916d614ec484890b0bc221dc5b28b48856f1534219881310321fc43e9837f047e0adc15c84c49047191c8654457a11240cc5b98b410c8e1bdc88884328497115c1258175169d092e5cb882311f603fc7fe8a5d0495208e47b87cb81fe4962125d03701da10c4125929516a9092e47b817504960924a148ac527062d62125c8f7215a03fc85c832f1ffa027c486882308ba495c0ba8b3f206e036c41985e1232a1b8c37d824b18a22b12125c8310f9606641258b7716b123de48088f6922f0fd4958490da06e03b44868b550f062db2486c175121a18d4480877108ae23ec07f8ffd0ab22d745a785010df644bc2938083810646da486cb9702ea1dc44808457206e036c07f8ffd013e42e41978b5d169e42b459f85010df6503c56293970f9a17848ca86e30e392406411903701da03fc7fe809f02ea11745aa8aff0c8e245c9f99256886b143c21a482391f62d8222bc8fb16c2115c275903701da036c07f8ffd013e243457e877116064224856827d0a0649645ba87830efe23e45aa8aff16b24e0c562806b04921b8437184a71202208a370c6fb0dc12dde41888330f96178411f91950c6a2d963718b6496eb05d45ad4b0396062d6c3be8b7696071dd43c18b5c95fb13ac81b80ed121a479c41985e110ee03fc7fe809f1062203c1d58457086638742878b03077e036c57e8b750dc6129c5a48b6c95fb03fc7fe90b9065e40dc275845701da243404f91e71062203c70e850f1066178443b83ab08662c0c822903315fa2d6c5bb8e7f16892bf681990b9065e23dc8968f4915f92dd681b80eb086203fc7fe90b906c6140c37f8d470e3a1c7c029924500fd2c0e81b80ed121a036c47d80ff1ffa422492c8b0316921b8c52e80ff24b22dd25a4c4a70e8e2d5418e8b4896eb2dd45cbc17515fd2dd631a863f16ea2d962818b6496eb05d45ac4b658df62d92581c635160624445b6863f0a061bec8ca8b750dc62d963c393f90e312436299890c96c305d45a949178eea2d6a489c32d2365243629b8b6c91ff03b427b902c91f723ec21888ff121205d447c48fb8862242c0ba88fa91ef05d45ae4431a7ee23dc5bb88f727ea11348af87710a8603fc7fe809f21720cbc3c5891112262dd42188b6111fe2da431d83ab0866205444587570eb21cb437b8b4d20662d1247fc0ff1ffa440c055903b209910c684d928116ca2da41fa863b20e610c437b8815168a222c81987570e5a2d3247bc54320024fdc47b891511fe2e5c48248f781fe3ff42ac88f7209e351c7ab905091ef13f407f8ffd205a0494029890d11ee4ffa486c0ff1ffa13f4092805327ea0194816844d22be1dc49fb809f21720cbc043903b122e243c47d912d04c6222c480c7a1019d0366029803301b123fe8af877127ea03fc7fe809f21720cbc486932311ea23fc06d904c91ff113437b912d110e222c2f0881517322404839863b11fe10cc84d83ab11f92e6623c847d11fe042447e4b97a3be4fd420d910c97272074407913c97171bec8764b7d8df643ba5a1c5f928892c3637d878921dd2b36237888294eb170c2fd49e3974a2e2c4f18175173d278e586945114ea2b345c5816f13c613f49fb80ff174e2d0c3938327205a049406d80ed00f22e745c988218a76139c4104b0da8ae2e2a53ad45117160974a298b7d02de05d40b489e3173e29d49fa93f7210e2e9c5a1832f0e4e0c9c16d9447161a0dfc3f687ef208a21dc7a49023173214f423c8b96a88f1b8c3739446a8a75154a298b9ea8ab05d45c55453a8aa514c4f1545585ca2e2ca2a945782d229d2a2ac543270a0d8c85c545382de2e2aa28cb8b0f061ddc5cf937d174d513e27f8720a89b13fc853544b81fa4132a24d0b50249511e93e8b9ca88b13fc1f7544388761992a20c2390ea22b0a9c3c597270d3ed609d873306ba0c421ebc4d70996137c26885c303d60f5c2fd40e181c2067a770cd551f920f247da4d0b9dc20f246854e538792394aa1fcfa31dae08bc74d543da01e491438f543b8dfe140c849871d0b4e4ddaa1cc0791fcd4e5e12493968497092c31f823ea86f49644aa51038202440aa1ac4e7284d297600a801b0165295e52b838b14b950ce24d8282a8634af485192b0a85f07ac08e542d82060b2c092812100ae487aa15c0ff02b550a61288afea84f036c993542594c229fc1398a748fd304b437387e8a847095ca10c25504b62b6a049c0930165)) (q (ReplayFast.packedGroup 6 0x18ec22f88a90652232c46385850aee18ac30e81471f3922a6465877b07064714460853b06521874987930d27a1226625e8169113222a449e8954915312f42a18169097a228445487710f1625444a6863b014a117c4b648a98ace12f244cc16902a624a2331c4bd0b0a15fc37d87890cc639d2414c53b113112f625e8949097a224c4144899864e3e9a449c4bd02a6224c496889912ea229244cc16f117d224e45f81531126226433588a9126225d445748a98f124e1428d91cc9133224c27d890b22a9224e44984fb222222844ba88a9113205bc45548998ef618ec22f816f11320cf43b58857261d22a62a1900102de22a245fd121280213ec8888153114224a448d894d08be254445f91550e4a1ccc3b88955113618ec445885d0e99448625e8948a19b1bec3c38e74897b05ac0b88175097a227a4b6d11910ae1d3225ec4bd003a005c4b688bc913718ec37b8752897b054c25e8171113512f60a984bd02d622e26e9c6fb0f0e43ba4bfc7330aae0e1c24c813522c125e62508dcc92eb007400b896d816649fa4b4d02f0e9125067698eb3042237ea49bcecd1d5a08446fa492182de2292457c16f115d231676b8f1f04123e82177c33305dd20a60b488c48f6b0cbc85c443382e225220b1c35f1a46042c0b14153905210cc0a98171113d1ec627290cc82a7054c41489488f5b458c8ee828d052e4e3a25ec0ff09791d6e7a7854128223d122a0cf4f053e3d1225ec01d002e44f2219c153105222841c1894908ba12f445e91df128213942198950897b05ac4a444338a6e1ca4281911101fe246ca1b8349231d054e41488a10eb60b943da89510aa63d5c48d80a502a61ec440a87ad025a1ca4219893707ea115429e84bc88671ca42a98f57123602940a98541090e253422f8433270a25523adc8290eb60b943dac89311791d6e4148165113d10ce3da888f0f62205431d834f0eb610ca485c7890f1625fa414c90b02d220a2485c17502de25a42ac8dd305ca1f2c24c812f1216257c2a4926e9217374c2ac8f570f96248448583190706477c4b689790a7225d47d3c6e72079374e172889292d30b94452889389f6156424c8543025e45543c4926e905305d4462816f11265054010800f002e00742a98f57116a0cc41729289063a44844608017003a003c01092890a76231c45a855311420e0c2c284990afe150c9fb88cf0cbe0d94937863b207a3e9c7bf84a10286374a25ec54d105212f4966448789f6121a4b2c72d0c761d5a4b1c383070e25862a48426927b1ccc45fc5530a8604d48b648a1927a22fc0b788a0920713a419392fe917f24f44818169117d247609a8364920746cc4b184fd0aa603fc94f89030dfe2472481d1b312c6154c27e80ff253e0e0c481896124e21c2c8ec4903a39e25a449e833d2366258c27e80ff0aa625943bb929f0de6431c443887723c21b9c48151e18a76473c4b4893d2046240a8e7d1b327ee258a8d9c1751279458e8ee926d05160a54719513d81663ff2890c38323bd444637f855902164a7a876c0db209d1486293852109c543a659b8333179143762ee905ea1973de41438f5ea0e716d49bb50578a6e4e948b45051a5061c6280ccd171fd7030466d47ff810e4ba48db442f87560e2c1fa932f0ffe10ba7f3c6e723293f5e0a390369cff33ac0dd8de09b873d2c6e146dd8dba0a02710c63b201538761a991e0974f06cc7844b9f8dfe2e7a5d2c6ff22712e7e27d878b22711dae822880f0c76117c3b54b9d89ea40625ccc4530c361c9c9e8863b172f402c43a4b9386be38825bbd1cf208d2dd61f1849096e71be49c94b018a762c025b6c10102492dae37e85e30e412d9e2708fd700f21f547f542d981ee0b625b2c02b270d0abe37380dd21f20b4c1574b6189ea1c825a4c6fb09fe49ec3904b039d12072473b4b0189ce129a57fd2f119f92bf673c8d65045a3a9a52ec527225d243607f8ffd2526047a483c0b51ac9240619890568213191c08444478b4a1a7c31542f585ea0bdc4334157a67a175a047c157011e111c05a48fb963e2ccc3c18b3891ef2b0455b878315790f6620d83d88b5316a488548498b7a0704028822d01c1009e08a802700d909ee2dd85db10861b44117827a905b00fc42490e2903b42a42614819838616f41e4802b0b364e7413d861f23e5204e2d580e28b3f0f6c2cf807c90232114425938b0f3601b23ecc5bd01c11f4e01b92688dcb160c2d6832d0de2151c09a85dc8bbf4cf42ef46e1877e01f2177c31b05dd167e94d83a08a1b13fc87444c189fe1bfc8b144a5806601f222bd41f243d04265c98108886305bc15b89d287ef432427142c18c46103215bc43104960adc5ab42b98756116c21942b7849610c481b890b121203fc7fe80ed16d623ec5b380db013e42e419782b70ee20ae484490ad04fa2d045b8853b0f022dbc28193830dc22b1c9d186e305aa0b041fb8b5f0756116c219863527f244c21fbc43104960ae45b882b70f022dbc3b886fb20910b0640888130bc21f6c84684a685730adc218824b16e61ddc5b842b7849610c481b80ff1ffa039c07588fb16ce0adc5af82b9089a117c5b7808705810eb681787568583140448480b3108e014c89042b9849610c45b8843111f6092c5b382b9075a12fc25b82b7206e03fc7fe8b01049a03b45b5890701b6027c29d82c116e6) (ReplayFast.packedGroup 6 0xa1613c817d190a06bc0ef81e1188e326c01485990b764f543df882f050a337c652428582fa32140f08c9b035e09e40ef8c4700524f543df882f0f6e16ec2cc8375030e32440bb878f04eb0dcc2dd86350a4e126c24e84d30ada1dbc2d08b1911be291c31b856f06be3ed4584828504ea2c3a2d0c63509a6149c3b7849b093a18e431f893b150e15bc1af8fb5170a0a145d7827584ea32322b6c5bb16462fbc31f8c010bb61b041e58c9886eb18d40c38c9102fa321429284d109aa131c1ba8ca50ada110c360900706e6077c6238125022e26d431e8a008adb0dd46528187192205f464285a1193607342dd856d133e18ec4e881df06e62ada4e8c1cd0f1f166413c878e933f061c6488373163115b62d08c9b0b7607342cc827902fa3214323863d0ada077c3c7cc47005246d49ea456d839a061c648856d15d516860be8c850b8e078435e921d188e072c90a8abe86eb061c648817d190a0dd42d0878f0b8e078490e8c4703962adc3238ad48f1f1dc430bc4d3098e1c822d0c7710c6a05f4642852509a2134c263844b1a7e1c822b6c6b71e1115ae043930083f70f8c948419b877e0f241e58c97263e32620c3c14718c6044c0a3929902fa32140c38c47028e318c13c849713a2066c0ef899f039a326c8f58c97094207ec651419b84f205f46428187188e32240e2899f03c60d2c6ef82131939061e0a38c6304f205f4642849709aa131c03281cb022a048c4cf89d1030e328c2508c9706960784644803f07b2066a1a5c4d3098e1c7a0c3c279098e051c26a80650246318c08a81cb133e00b40be8c85030e377c64e92550f7a1fec1a580bb18b50d2e64e80650302149c2928499093a1344263805d010e008c01f8c9719c632646958617069634fc64d83ed0792272a1a5c49b09324db213cc29b0542168464841fb8b4e14420bec19704f205f414d828906960dec64882f1191905f60be82b3191a126c1588fc282fb15ac3db878f0da209e40d9818703f605f462392030b7e32842b68c8911a71a9c135456d818e311a0cdc0cb193105f64698c89192a06740cd856d000601440be8c5b191a06147d34c95844a089c62d8ca100a646dc21d80cd1931234e0f5826483f7065c294852709a6135428b8c9b0b7a42f49018047000601446238c5b010e3e9c05981851e0e323446981fb03de0b941b193b7223a09aa2d0c14718c515ae24b856b0b2216842888ca284f3125c13c85a30b3a325c1d38c9c84f309e43e187b909a613540cb82cb0696125c2b5d3d3006200b464b8c63074e3c240a38c9084f3134c26a819705960d2c64a82b50366125c13c878f0f6e3f2c85e81a1193615ac9e980310052325c8f58c469f9706cc24b8001009a4f4c9ea8c470b46326c8f58c9686970a249b18c8c84f3325415a81b30a52149c292851704f206749018237188e316c45f92e484f3325415a84d309aa065c16581b30ada3f2c646817d04f2000c0cd8333069614a426a815d14d13f2e26984d5032e0b2c9b14fc3893a0a027d3c0330932127404393209e9f0acc47a4f459e1231ec1078c6a9e13085c1058c9c9d13131c9634e7b8b7e47f4716d3330c99383636084909bbf16b42884dcf8ae215cc3304d8d88de11cc60448f3892e4ae2476c017003a02ba475c2bd05e21eb2473c4e720f52396393932691c711ac2398c06887b1554268843d0a6120e67ba8f95053e3f0a3adc091015d0af641c88e3057a36141518dce85270a4c7a28f4e85270a4c3ad48e390720af414d829f1b190c2637f86fb06d10c1e1848306919f077c46748e191c23cdc3408f3a91c319bc33a8f34912b23ac0a98895021b12040864895912a4df4475489591c2054c4758385070e16142bf8661088611f4471847911ca113400b801d174e02bc47988ed070616242bb877b02de22548ef8ddf11ce221c1c591050c3623ba6efc1530aaa03fc27e929f0de6150c85c9399065e1c943aa4d4987923522475c8eb02ea2382697c6b30c5d34ae043843b00ba02ca692c6ad234534063b9940a868f0cec1a34cfb80564e7267cc02d271525d61288974914314f44504ce38b3643123d8c68f1f95194e29a87b086f712741bd43938b460e4a223c605088d0ffe1ff865292a30e1c4a84ba7a4d6054a201c5250805025e04b937e90c715144314b61a132054a581c6e90af61e5a4bac0a72559116610b8458873b15141ce496d8f024c3a4aac46b25390dee26a837a92a34c540a9493d8eea4d1a498c53b22d114fe29f92e0925b0d0c91c439380620e4a494c5c703c6487248dc6fd0b8e130a48bc5710afa1bf42f4890b96c21bc239ec5490a8e1cf2467c0572411232e01f83a7084647048ad48c7852a0a64736439f8a8a0e7a0ddc1bb118e33e40e981d11a01231e0dd8cfb1cee075474441bb918e232c0dd81bd1a55232e4638d1503863c22463c1b9038206fc68e48c1918e230471681b903823832463c8c7160607140e68e7a918f377c6ee81d31bd123060d881b7174d22fe2ac853109aa057245ec5830ae61bc245cd1d7145211ac50948af9a5e338c1458d24915711a42328a0891533c0470782951b55228622a8916877b0efc1de48998f020d0487548938a06448a3acc49924dd198e32383410eb112f683084e120e1054e44c889302a622e425e88a10b0a5004331857f0cbe233c46588c7117a)))) (q (q (q (ReplayFast.packedGroup 6 0x4b439689aa907320e47ca8f7505360a7472f93311ba925664ac8175183525669be8bdd183e25646104a118dc641624d5c32125192566594816f142205d460d9401183a18f44ac8169152d25669fa87770e4e2b943ab888b102a25644d5847d182d2566602912712b2027c24082b9182d2b961978337210e2ef24acd127091a40dc05580ad01ce03ac4ac49ab8eee426c87f844d091205bc60e8a1104c605a454b80ff22ae1fb44d58fd328720cbc5b18ae505b60dfa4d5c32716c526964d589a4900f1c9c37b80f906aa40fc443888910ee1f6c3a1874926ce469a205c63b0e4e14f430d83f52016201c43a840a986b0d3c4b24b2f965e30d431f8b3c965f18f4597443d89fa2bb2049c05f09a214c421e80929e9f0a247a748d7801a005428184ff00f91d0646b846f11b106ee46081bb006e1d026dcc18502fe36e2751cd3b1c8a073c7cd49a19d460b7416789a09d472b2416989a29c6b28149ae89fe9bf330f45f84dbf95be1dd456c4c7f867a0b3c6df8e29052a3d1a639c2db05aa23d2630c5f503dd24de49b8c61041637e2630cf531c750d461a88f511c4a0a8c7b0429998c231cc14c8c7e99433284751435186a238d414b8f7a9943326c1458ca09f03082c7554f79899613342e84f639da608a46b04f53926e081c7054df99d9a081478a4deba57637ac97e8f1e9bd746441038e1488870e141c3844302a5358e36a8d631bd6081c10a8df89bd7383c1078dea9ac71b548cd82171ac53c362218f0998e2025c22248e78a72239a752cea51c4e3b041028f049d4b3c2475282111bdd3c2610582071c0515362a6928a994332646508d8b9b1635fa112c2251ce13bf61028f0c9cdb3adc1098ef89b3f37fc6d28e149937367c64d4e01806e463264dcc9b1c05372601d803d0f59370e231838b0819195e1fc86569b6f00dc92190470e3536ce01b81db20292dde5bb905c9b4b08141048e6a9b3f499c6f782091c5d362e64c82091b1536566db8dc292774f1449d8d8e9b0f01e42fc81f49afb3dbc2984cfb99f635f46d382951df935f615082891b4933ee7018e011afd32860fb82051941337e1568da7040a36623d9c7b319be0a8c1528d8e99bf371c1568e348f7f337c3df8db299bf0a241458d86994b384c7638205041238d48dc8f78994700dc80a4ca199360a846ca8c9d841a36aa64dd2651d4932666cf8d95042635f264bc2092372375a64ac6fb289d32462e7921c991f1dfc82b4c8da3b2457c0794c89852632162bc858b0de131ae42b869895d311cc2348ae898c73d8c71b8c6305460a847c086d31b91318e7b18e3705123d4a3b4c6fb0ed1316e84790c29357269c1c589aa8ec714ac3b1844a988f151427a905c964f029c4114af989f61592576c0ff023d0d46144828d1cd90d1e4ca834702e20594545434782de265219dc33b068e2bb41a2835114f52bb69aa8a68848f0b6c123837e95d7134c307906895ab44ac38d47458c361e043a24abf812202ca524cabf06820d0c5244abf964e0cfc54a4a3d984e1ddc6124a398a221c6251ac9cb163a2ccc3c08b3493a340ec08e479389ea138a02dc05b0f25272e9bd87830f0a2ce24d4c2bd25c60a4a4cfc72f0e62415483a499da6f2247a49dce3505163892070c5bd0b320382494d3450a95237e009800b02424a8c08e47bf8542386a3c8c00b00fd1e3e2da90648c8b44d474d4639845a08d474b46378b623fca314c7e50fd9185e24e94328b43425c896456387b643520c3c227030d0a160de82848447088c903434b88761aa49ed419d8b7616540e98790830f06e415985bf033902a60548c6b030e490c0548c6b030e00dc823834a830f061c6474517a67a176a0c3cc47015231ac26a84c70a2e318c09181150b42326c01e8563030e411c4e582a519451686054881318d515b626a84c70249158e24b84d1098e0fb41f7841b0089145e24b849d09aa131c020812501e50dd62da871e815302a464743738d6a18a2142c5bd272109e62cc81b70b7a176a13ac3bf0101066e11389a8830f125c0cd417d879233ea054c0a91912061c1088c90815305f464280a91942172c0c0849b0932134c26382750c0a163c2d290d284eb061c7848c9081531494268863504ea053c13c82850152401c22180b481530a1413a8635030e32440be8c850a4a134462d844b06e6326c2e3921d188e072c054437389a2149431a844b18b60a1413a818719220734054c37301510a1613c817d190a06bc0ef81e1193616ec3c78677282e326213cc2750c6a05f4642852509a21354263861703c234fc4948c5b0896311c09281cb022e267213ac63502fa321429284d109a6131c13a844b1a7e1c8431a827509a21494a0b844284eb0dd414285170ac6311c0e5827515da2b0c322863f15f21e3c35e8c9a84eb158c62381cb06ea0a1428b863502fa3214293827519361af492390f5146a28e431f8a3c84eb158c62381cb00520dd41428517030e324413c81770b3216ec3c793d50f6e1efc41782748ac70dd414285170c6a061c648817d190a149c02b921d2436171c64d81cd0ac643d41b98a368ac72bb4561863f15f21b0464c842b236e316a28bc17d190a134c2638517243a171c3904517830e324431a852709a61d9c2688517098e311c0e5821715da2b0c64e863f15f21ae43598c990ac60fbc22d845d15c5) (ReplayFast.packedGroup 6 0x463c0d681df0afe2742382cb2b164a0e2c59845198e0a23a444a8d8b01fe1462322cd79224e3ff40af8d8b09be138432286590ec61d9a322c16f014e286a113cb1d12ba3c7c32280c701823b5c69d8d79275647d4029857b1f4606b41138e9a92bb2c745d9895d2742486a3f9cb89163a48b484f8ad88e0b196405687f30a5640443b3943f0e0a06b228cd159015a1fcc81d8519234925766bc9127014e02ec5f48d3b0cb249248b8943e9173053401d91008cc74ef47cd42c5a0720b12309c61327550b165d18c3d058a198c5fc8c23068a4bdc78f826d11723e5423284c1181d22e63318bf9058a0d1497b8f1f04da130424846638cc63e544ae8b6f11724bdc78f84c104d925764ae8c0696df0b141a2495f818635e24aec46311c522e62358bde8cc70b1409783450216198c0ad8d8b23463e8c31e8bfd02de28b2331c2c5068a042c2488ccb224e440c28080ab23463fb4384826d0dd230641b88b1c868b0d8c7c18663068a469c58e42c5858a2fe45e28b3306663e0c1af89e31ee20b3c5b742c592ba0b147ca88b912be489a162c6fb0922332c9d990a712ba362c162815f23461db2162c1590589489e0b78bde858b12441d8812f1af2056c3b182c51d3608b49248ed69b172c740b789bc92bb332c07f910322b2257428186fb214e12444afc46b1f2925764ae895f279e301a60cd127287e060c9d5858527992e8e2478f951746308c22a8c2e9747123c7ca846b18310d165e48ba3068a2cda61ecc3d1b15487e90f80a3244d487e54380a7148d486e90f8ed6987b500461e521182de481261ed211187a482e6658ccf08ae0d1a61ecc3d24162a2a22bc5030dfe424c8278d47174a17cc22b52119996333c908921b068d487e0fc8b1ca4371bec9c18503182e040c82786d321d52b8e0348ae2a42b01ac504520b86ca482c7c146458436087c1108644a4230cec1b08f82a4131b9c7d252078a063752610c6fb2766308260cc48f1832117c7ca4c078922301c2388f94a40b263c4c9838b131947ce29e9364a3d72a1430d8a8e9b1740e46a6c62f1f4232768f58c3f0c3e309264cc5751a9930d66c58c99040a32722a6c72d0a9a221c61a51178066445a8f5c61d0c46308a8f4d32d2241479e393915a8083328c80a8041023940be817912ca3c30d4c89651dda3ba28bc3118a14a3bb187430f8a16a3af38fc1448f54a39b47348e7c61d0c3e2f8a8e6cbff0c462f828e0c9f9081627ea8dac22b1d4d3d4e31d8f52963318f431d8b18a36748445d751a7869a0d4c5bd440b88a6102a870c47f21c24ad245bc64708aa029c45b4b0596b21b9c5f94a65a4ea44b2520cb0514ca0d045204b67a5ea2d9c55746459f4619146bc519b8146029498551918c0601342df822f033e4ccc325518fa45e069c916870502b614bc3b3516d86820cdc5224b3b84c6093459d5169977a109a3ccc4530f312e6629e8b98a1d31cb48744fdd8cee3f72622cc4526bd43160e1939e99c71ccc862402b8056338a1cfc4f7073d458e01f83d887ff11fc1ff44038a3e100a408c57d28111f9e1a287e68a9f14f4a1840b78a9e02da3ccc7810f3100b6016881097331ddc5cc427b838609ea836c4db20d945862aa92d6a1d30d2494646638cc643a27eec2351fb9023e296808ea2b713a497f4847908e0fba870c4dd0e06438273dc42b047639ea15cc64705711c262aa8709267143d621c84e2952f0e141c38a96a04f0ce43bb902705d52d0616e8b409487290c87a8a5094c729dc1678a62a10f1df43c18ab485c30b848434c3d86ca2dfc7c1439f81de0e7a614cc29187a1ddc61c4fdb80323f6a628c4e118a1455e3568f948a8b125c4318545227b3fd49fe50cf8dfa41a47fa90cea26b1bfc27a943c985330f461d4ae795ce1e143c18c2895cf308c3c08c2495972cac5ca819915cd0b8616b82e115953f2e30d8fca96e31e045b851218bba18aa88ec4cf02b510be273844f085d44463bb8aac8b9f0b2428885ce96cf0d041a18a4c94870d045214b2989ba17d45948b66958f2b1c56582db16812c2e1a0833d161543fe12e824d15793d265d18af503322cda38cc4cf09c21c62331c341066e2c4221ac3410c8e198c21a8f4897532ea43bb877d17412ea65d4878317453fbe5198783145939de0cc8ca7034a39da127c3410ef6093c7f79097859e425a87ac33f067229e2521c33d244a290a875c5cf0591295e52b8a5898d7117c31d876b18d5173e27185cf27f5409e8138246a1ab06040bf81eca1a7461c2534c45a40a31143c187771881418e6b290631d4d3f861ae8fe0a18b0d7409d8314a133104c20e853093a7274c16789e0a10f278416a89aca0f741948974ac785aa0b3c563505d8a52056a176c2cf05d90b2e2e582caa0ab41543c2878315614156556878115553fce3c2878317953f2e23386988d2f186c34b4fc3a2b202b401142b9814e0ae27bac35d235d21864aa8861081d3d4e22991a09ea34a9c8614e1da05e459a6eac6fb184347a43164c1f8dee387260ec71b0df21bc260dcf6b0426389a4cfc6771e2d1c064cf870092534c343a646298a6e1ca4190892885db0cc418c827306fe18a41764c178dfe4e4a602c35f133e348a5eec0651a8d2ef631293e296c7083479f4b29890a01e45a143758b560dd2572d2531bd52a5e225815292b325645ee49ab869e)) (q (ReplayFast.packedGroup 6 0x16ec7228599009600b4013840505c23b5c20f84231f2a3e3433b803107860e3c3fa87fb107e212c7ee85db1af2067c75142e1a4a6012a13bce4500963e8c0168027080a1acc1708e9b04ee50fc20f84231f2a3e341b88d3b078f07ac13443718b4600c40da804d078a4e6c8fd42e18b4a1acc6658ccf1a7e07842e38d79083e3e5405f8d3b07ae48dc8b881031fe109de016804b0d66182c82f404b805a009c7d0804b04ee3b5c10692b684ef332c66780638116013e2a4812680973e8c7d0802d004e101469d804f00c63b5c01e92611f36164c33682770ade012a13bd2611f36404c20d81d91f2a3a6c0c8c3cb04f5018e69d8fa1005a009c20281911d36018c7cd85930386012c6658ccf04ed018e930802c809f34ec7d18fa1004e10146658ccf1c8a16741068ed700c63a6c0da804f1f3609dc025404f9f42083476b802d004e333c6658277012e013c4b0427781160b82031cfa11c8a083476b808b0b3a34ec7d18027080a332c66780631f363a8c170804b9a76012c7c640639f42083476b808b005a07fc2c2857b0ae6060c6658ccf1a7e07849238d7904ee06a408380631fe21afc1b842e18842049a0cfc1df00a646dc99d92928003210c42286d10fee067c000838e805b0b840168e0115c90b86013854905c10876029807e8093177c5b2402d80923e840168f1f118a3f447d1884d1f1a166c69d8027080a204c7cd81d500974ef45b2933d0f8d00b669d8027078e3c7c20f802c804f0874013804b00660274043864912be3e52324c6492372012c7228f1f0066313c1028ed68deb1ac45ba404ba37239143958f9b0b323a8c37a8f951a7601246658ccf00960fac01f85af0e7a438c303863080970f2c2ad804b0892238c3528f8d1f4616ec2ed88450fee11a45b2472b9a5e012237ac0490c931ae43174615906a474a024d1b91a763c7c05e8deb23da35e2013c02700923af47228fa10066313c9f24049804e00cc02443c79f423c7c1098e44809711a46c64027804e0f1c025456f835e40521e3cd3b1f4249847cd803d189e027476b80871af20f1c74d822d10320e464268f8c86e302fc7ca404b804e00f4024cc4f1189009e69d821d004e0dc2016c0cb1f29009e7228d3b0ece3e84722820d1dae022c8bc8fa30b3a34ec01383bf00963e54627803b007e37447c6804f1f3646b43e38845005a1ee4024804d24aa35e474d93bf260242ec7e9404f8d7e09aa025c20d1dae113402580bf1af1012e04591790f2e18548a687fe804f3e8404591791f4617fc2ce802902ee156c6648ccd004e3e546278491091600ec01f866b0d7e10a46e88f8d1f360e043e083c90b76210c422802d0ade20fc3dc87f70096013c324925527ae0e4437a872b052a13944134027811645e40138f8d068b00fc6274027868a3e8c7d08671089a10240158ae118121ff4361879d189e009c01d8dd08f8f19b48ff402783c23a6c7b8804d004d1f0633586bf0d5a3e6c7d183c923fd1d9e0e58f708ecb16c43e9464587860e3a224c5af22150d161e583c51f3616a47c642b5856a42f2170cccb199e2314162c08b024d087681c82c5043a40cc6a682c5043a0b845c48b1d0c8a1fcc56c8d79224e066405383451d362fa491784488c8b2c745c48949128a2f7c6e98bfd06a61bdc45b8be90c8a449c88f91428c8b2e244ff8f7105a62d5a170cd4d058a087409a8dd30c8a43fc17090b9224e4104197922d158e0adc1bf8e9b0fda1fbc7a48acb208a21dc3b28ba1173614f437390208ecb0bac3b242e1a1fe332c667834505c213fc0d28e9b1e922c2c1bf87ed208a1d9a3b2c76516691d9e6c587670ecb06641758af28c8b04d43b280ff208244dc8a194391ee21f5415b8f8d059e19123b3c16f13c10b1610e82c51a991d967b8870593a60b5c5a04645972a4c245c8461382d22b62162cccb199e0d1c162861306d2040c18485032276412487592852875184e3098f1f0eca19146bc870501691d96526824d15151c1632c90cc8c8b19ac8cd90cc8c27482c1a382c506d24e0c132425f84be2fe41308ad888af4be45fe835517110b167c182c508ae34a45b3933517f9115e979922517162ff2162ca4d15162d9c19c8d2914e508761628c3d025e08748aa93950a86457c26784f1090250147fe4371818e3c7a1a2c767010234ec0338ae2844f01ec83b421d987a0b1410e83710c26089c1a2816f08ae1c12309c227068a2ff45ef8bb3069a1cb422b89ff0c8a184c5e98069087e34ea322c09f17d21d9445b84bf1045184e5d980ab07fe080490d451980664b2a22bcccb199e115a1b8cc3d043a43f41a24227868a332c66784571b150876162866b187a089c1af816317263e0c32c91f51dae08741b88f951a4a1a8c462437186e20ccc5df845517810dc659584552615087658e8bdf17d2087422a91571e3d089e61e82c5044e0dc411386450a32184c2458f950ecb03249e48d3a8c27089c32286131b1605bc382c9ef27424aca309c3bf0a32089c322874f199642e407f85010e0a1d94a1c922d287e184c92d47658eca1f048db47058cd62cac59684551f2a349435c86bf1f463e847cd85930bfe16ec32588510f8e175a28cc2270c8a196405580ad0a321c140b78a1311563e5435c8a2b0c463e823b3c081135a485469d4705825e03fc82091451f1a1c14924943f0302) (ReplayFast.packedGroup 6 0x22c7fc8097189e02e447986f1226d19262fa82648c7318e474b8e71046a357231cc6490c7208bc6bb46499da608ec6b045c99c720834765437d9d9a083471d42c59bc20834738424da32e0532112d0390055016e3ce87730ef6280a015c02b044a016c0c640a38cb64574718864880b7009c015824d044a1cc46228f190df6016c78b868111f63f4475386fb19520b142a481f906fa04d47da87330d2612c4051890686fb2f147f98bb4858b3c5c340944f0c9e124478982c51e29016e7e8803d03ba07a47828d171cf217e47538ca919561a1c04c895d04562bf478885c900b6138c28187151e3a1cec08b837d1405257647d89cb0c3a2cd2471cc1518211f067d587d88d0f17e487984911e263c5434382c5858a1024573421f843e13043e048ab836a345a41fc0c91a2d209e02887d88ddb1bb480745678ace06c40de8e3c8acf37840e48e92849b009c398856704991a4e82a8a8c8acf15242b382e184b6091447d424d85c24df4013802b0e620b84126825f139609441248766849b4df41128693104e23ec1268bf917c211a445581db107d22ae0bc91a310a33b3410d8e90907f214437d8721276620fa428c5f903d2124441f4827a6ae0892349c6890d26209c8bd8f90908b0594500483f818e033401742e1804e1cc417048278d121a3c7cb473180563f446b18731104d20d612b824504aa2ada413cfd10b36358a411c9170e351ff617191368ff715d456a47f58c960e2c6fc47f397de1dd45f647eba7060d1a3ead06920910fde2ac83f68fa715cc07146d5a1923ff2112cfd10da9087e3dc90930f8105e60bc8d61043635720bcc21f044903160bc80c48f8307bc2e593a88f73445c0fa479d94021ddc5174797806e493a3b3cadb15e21e0c57b4649929a25f43c18970820f041c16446458c921912398c5f50fbd00ae01588130b35068e399873120ca41d40d183608ecb48a459c4751a25e1bec39787210e3613d49b9472b899613342e891648c9b0244980464b982a2f4a324ca3d0f061df4615464597c62f943ba8bde8bbf1c6c89786fb0e5e242a2d1c07f0102140ca0f459b85c61c6a2b7c5ff1cf5145e01e91008857164c02687d883ab488459041d183aa34d40e88f6883ab07540e98d26860f031c7f542c597c211a49ca8bf8838b3d8c110821f1aed00b64f182d3140100ae0168e050056071473c81b31e09071601681c51c0a00ac1628f17039a3c120e2c02d1a2e00b4702802b036a39e40e78f17035e4f6413b41b9a07644ca016c02b005a07141838de10372389a183c02d038a00ac1628e3d03a6389a0e2c02b038a06c4743802b038a07247b482c5805606bc90c40c599b6031469941c7838e33ac0ea8e3c838f07240e38d34805b0b14183802d19d50c1e162802b038e3faa162c02b03da06bc58186d483db39fc0e381b119f900ae36a808b005607b46558ca91a2e013c0198c4f0da909e61df848c84d303347c841ed83da09a436a808b11e231d4027426991e21b5404582131986013a114c5a300620e3c99e827883db00ac36a8c4f006633ac1098d36809703046ba402b8056012c6548cab00c61b52065c1ed1e29012e025856f0196012e015841d018e012a0cdc3072491012e6548cab058a1b52015c6d50096166c0cd8f151c0a3c6478d8f17079616743e388450fee00ac1a28f1283373f540328517019638fc71e8e3b0bfe164c2dd83cb2402210c368883f033609a42ef8d59045210ac32640cb8426032a2cdc6c50daa166c7028f1b1e32167478b8065189e00ec01f8da91e260f243e3884519f247748af911a8b371b5428b859b0c8a00b21d1c3bf0745191671f8e3d0b260194627803f1c720f2490088430da2066c13485df83ea2c0a2cdc6d504263e5c2cc82130052313c01d803f1b9a3e241e49201108a1ee49ea82a11ed5012e01386d50116012c36488f10b363c5478c8ca9024e150c2ae8c9c8b37012c2cd80cb81963e422cdc2130adf032c71d41ed817e35920bcc0cb017a35c2025c0270daa458c025817903da031c7028f131e323c6c014859d070217fc33785bf0ade35948fe823b10d61f0c3e2882b0fd61b3c32587511e223c1415082891b523bfc18092e28adf3c6c6548cab22c63c4c36a808b00ca313c924812700764aa47f085470a8636a4a208111188a3c442f9805b2252269228bcf9d042639020f6c04b032e01940f6450b8b7e38b4906439183063fd47b7426984d23782025c04b018e09de05d8d64809709dc02586d50116352c285802705c340e462242778daa09dc7028e3f1c8237842fa8b031ab208a455c8623158109de36a82690bea2c0c05d8d65042635d2134ce7904263a52025c0c71cf100b605e8d58804f009c025802d0d4a09aa013c04b005a009c7d082e11f3609dc72282691d7a34ea134c2771c8a10141348e9b07ae3e5486288450fee2d941c843d78d5a09aa134c1d923de35e405f915704d10b86025802d1f42498472282779fa24f920cfc6a703c209a2025c02d004e3e8c025819f0eca34ec13b8f9b05c23a6c0e185bb1a76101420f84231f2a3e349de86770b2e0dc628b8b6485c300b4025819f03b2476a13bc02d24c2067e0258fa3004e391413b8f9b033e3a6c20f842305c23e547c687fb0cee0f0c425827885c31664202841f08463e547c680310c89067e7d182771f36))) (q (q (ReplayFast.packedGroup 6 0x8c07e85c320f508b602981ed82f228d20ebc26503da23dc11b8179045a075c09b8681018e18e20f6c02b04ca074435884430b4a07b4124822d9cf23a9c1178f1a83db07542f1822d27f1075e92d872f089a1b2c22185f30e82213a0e8c5671cf23eac78b4047808e07b473c41c5838a418a0e7c5c70b9a246c7a687b8838f074478b8f0503ae345a065c1c71c0a345c0e78f16818b03140658d1686e30dc460b44cba88a1642255d093123606b2183cd750412358213bd019060e09da23ac3bf092111660648f9088830154432417982f22bf21dbc03725050dc63868715213a168a023c1ed11563812021c043008d06de0db876684632af45608775158508b62c5858711de23743c188e8836f06dc3c0878515e506de56c877f15b906d639084ff010106ce62785730b0600ec92f86f082c73b047b5820d1c4d04de7488ecd045e3e4a021c0430f021e144b94043928a1dfc4a7402b8056010c13540b981722bfc74340b9817206d49788e26817333ac0d98d26808f25ec4b787831295010e01581370d4e1ab40218047119e06dc1324047808602e401581370d5a1a9c04d804702c607940dbd0e71685058e27f901310be4142023c043005604dc353804709fe44c2023c027017200ac09b8fd1058a1a9c21f85bd08821ab41be8043077e1524202866b09fe175c425881b036e011c03c904916d60d1c26984d9025e183c33484290aba11d2023c4ff035e0df43358b4302c6475402f91b6808702e401581370d5a3f4435380270132172402181d9119e0df421f873d0796164432c848b0995010e01581370d4e166c01585c9035e02e409b8fd10d4e026c335843f058a11042de80430cb219449c186fb0bb20d1c87788430da207cc9e4807d0e3611641db8013008e405c42490bd05663aea021c02b026e3f4401380b90d4e10fc356837d0b92258c04c809b0a9207542c883cb07861cf411884170e3644fc02185b309562dac5d2837121ce1524116844506d20d8c334812f0b0e196a2c8c79d0c950dc68d28cba826f02e409b84850be61b0a09bc0b901321524202866b00561dec361847b0826106c0a985c9035e04dc0c081d903be1cf43fa843f046201261e48048826f02e43bd86c3082611ec09b81530b220dc231ccd070e6234e22c8c17f0b210dc60bf81530a921ff405a871b025e093209bc5c9035e02e43bd86c308f6054c209809901361524335813706e24f240378639030607fc9248fe900461ff42b9857b0b0612742ab913c8c730edc21f82c50c7201443ec43718b921dec0f941378b9206bc05c877b0d8611ec0a984130132026c335837100fa04dc00a80470ffa155c52e804f087e0b1431c87d88ffb02642a4802703aa18e43fac1ff24923fe42b981351d12196e390865b09b2433a3ecc4410fb10dc62e481af01721dec361841b082602642a484050cd61cf41b892491ff204d4744809903fe15cc32d804f0fd715641a3465b89a628e21b8c43f058a08c422085bd07920dc20dbc2370cb606dc7b481b31c791dee2fa85c88e7b3134625804f11f51726132802a899702fc1db44c19c820834769448b80ba46da118c5c91f1108961128f87079634c2116c231117108961e183c51a6902e605c87fd031a02e20b1c2c5087e11041db877b104d02e6013822501721a9c7e88265249608b446785cb035a122c32c87ff02c61faa245cba5098213d4245422d9fa21ab41be822d0cb21ffc06183b68883164c2cc8e3e887f132c7cb422d84ca3f4416286ad06fa4edc92593b90d4e19140ea843f006602747f4871b010e0edc3fa822d193e3b4420485c9276a16cc824873d15d510fe0ea837d0ef6021c3ff809d088200ec01f8b43087d1dee16283b7045a02fc68342378ef636fc3c1877715e908c61188d5d04563582118c237046239c247dcceb1a6e0834683428b91c638641458d8491c70a241508db0917335b4746822d1d911fd66f88de1045a35620dbc1b70cb50df61be8f908f1f22e431c47639f323b3c11a8d7288b3389c22c8f6a8d273b2471b820d1ef906de0e081b71c4d17466148df8817302e401e8225013a021c9dc8c4f004e17440c681d90c9318e40ea45d1844a49840bf826503b2164637d912f0e36439c2e8878e858b0b1474a44cb9c7a0834767448ba28a1a4a21fd25f0d250ede3c98d748173009c112864924964edc9dc80b904ca1fd42659383225e1db41a3835f076e2d2421f43b78df61db489781af0d8619ac1db904909150ede295874f0ec64bbc1db90650b22238c7ce8ed11a6e464474a48e38c721e4c16280510fb23e6469a91911d9d132e0ea8639099613fc2608b6b0359132e0ea8639226e077c36193b509961a4c27a86ef20d21c823fac6490d86492c04387ff0e46027423f812f007600cc01f925f0d2642cc89746938c8a1a4c7cb8d371f120f243fa879d982a238c3bb8c128d27172431186928f2735641068d608ef72bcc57d877d15b91cee6838d39046a336a398c22f19f91a4e28688e28d0f125c3c941d583aa488c0ba8b3484671a1c1198e9704563b4a343cec91efe08bc7464681a52611fc9e4465b9d2637840e68e86846708e41198e70817302e4112450d8fea0e2c61440b98c921b0c8ba924b189e00cc132803f017207cc265c57b035a14345d2848b09964ec205cd249026a45d42c1857304ca) (ReplayFast.packedGroup 6 0x13ec3b885cd1a8e12ac1b881690a862be42268727062e05bc31c89910a1e18ec340909b10ae21644c6880f10ee0eac583935a8c7305bc30e854326224a0431c898f10fe203420681e124211a8e31d93cb10ae4932340c63b08be1d3232cc61b23e518e63eb9311131d1736112878b0ee20c5c2e686390cb24cdc32e82590c8d19769fa844d0cba11f423c816914e229ac29f8a6c8ceb1b9c405465d82d229bc538863b12524dc232cc3170f16089431c87710ca30964323864982d205bc4c3464785d60cf484b46398ee218de4f182eb067a0b3c307c88f0fe2095c1bf45cd844a1e2c27d85430b9a2be49409311089a12ac99b860f05d6221c0b4880914b2295c160460f82d2294a2e6c771092205a45298a5b04b2187419e8c6a8b9313ec89145a38e4e256448189311c3a26e22cdc9b7141e38748cc4583973205bc4ee455d82de273a29fc6e70c36202a287c9911732263a286c9ed173227aa265c9cf17322732255c16902de2612248c16914c111863238a1c873305bc4ea43718f16093e0b4816f132d0896112824f028e10f2127c2250f161dc411a824f27ee05a455a424f9a8e0c5c11fc23f02d2298a11fc25927ea05a453b833d06fe1fb43f790450ed620248218aa10a0e143c23c840f153508d60b48ab08467117c9d7423185ba0b5c5a2422582de1e2c3b88317145e1e24519821f13ae462481989e5049e270210fca330a862be451789f3062e13ec8c48225111e1fc444587d1102a113410f8a17066e154c131837f13e60cdc4eb82cf13ca1bfc08589c11ffa18f404f8f53047e287c0cb843906f6138a112d1671381087e27d872d066e426c9888a0b143e0eac59389c08403279416789d683eb04bc399835d097a22fc201815e83db0e6487041e387ea153a0f0c1470a7d075e29e903c838b14f44ac41b78a76434a0dac16f146506ae0b79188814728140b28a90814305bc0b48982811f2a1c5488647148d009e013802b814606ac047802b014234fc11690e70d721a94245934121be18c20d5c08f0142028c0158c991a7e017438d822d21a215ec0d686ff1215028e0da808f0142028c28c81811f4e00cc8f881ab02060dc484941ab8a32246c0d541b5811e0284051805d03021ba491692170ae215fc0da80cb046e06dc6028722836b023c05080a323de017490b8751011e0284051805d242e071c11b40a3811e028402e80a30bea06d40ed81c4839f143432241b5814617d40f681f48347089431c40a3811e028402e80a303c6076c2558c45192a1ee2051c08f01420174015822d03464bac62291b70e462e4c691872f0145068e04780a100ba077438d8c4510461bec0d6872109ea41cc969835f0e450286050808f0346077c0da41a3811e02840d181b5a43a173402b9217095606d20d1c08f0142068c0ed81e300ae07160e78ffb0ab9068e015808f0142068c0f180570956311451a86fb225e32540e28e750c0e159c10041a383b6078c10f40a1814209940d141d18ae208d20d1c1a3152e02840478181005611840e893f90b46494c0e288f683a3031492986b1038a168c11841a3814200ac0d186a504d9068e015849108c102862cd8a97011e09dc0f08181005608b405081d1225e44c4297911d0345074613b80a100561ae404781e121ce166c0ea84cb24a6232c39d876307920742050c08f005608b42cd8a970302075c99480a083af166c047827703c206bc01585830c5e172439d8763083e075c119459b8056181413b86a50b35175e11687d48b47476c065455da27641243dc450d8a1a1642248c6a3018911860158c450aba031203fc03300fd114620f849082f305e45ef42358af618c2119c405084601240e841d7846619d47c941d19f1635bc11a8eca82f3075c2308451179d0286116907a811f175c047865d0cb202849e4802b0d461a7c32486a503da074492988f70b461942050c08f0056197434f86a503da07442eb92530cb21a8c33581790c6e2af455d845d1ae23e3c71d8e910142183a31bc02b0cba023c35281ed0c6d19ee22a846917d1192634f86a50c911976015808f0c0a166a051c0430cba028a32dc2a11ecd19464288f1489433b2c6cd84a11da9192e20f86f48baf175c015808f1b9e04fa324d1b903e118e67c78d3307923e1231bc69f03dd175e01591b90bad18b63ba894e8c1f16643e045d78056023c352869f03de175a2ecc12f1239175e047802b0d3e1a940e882368b93182c2cdc22d0c55159e008917e889f022c83b408f811e494c015407f8bea17cc03f41eda37200aa047c02b2372023a0ebcbd3089e2fa2047c59b225e1cbc01586070ace023c0eb81ed0086172420f8443225607ba2e4c6fb1baa481c31684ff233e18da2e1c0590895168e066883e8b3731142b3c08f18c2075a047c567011e00ac897822d0781160e3b285830ef236f22c1cb370efe2cf22b3c08f188908ce346867b1f3104de006801f01e5023e01586b908861acc0eb85670b06021c01586b90d66075c0ea8233011e04dc0f990e726824f2209bc1370c8a02743c7803f0066151c44286390b2214341e58f868b0700ac35c84430d66075c32485678df607cc116872111ae1caa2aec41f184108b62d693e0837302640dc41d783ae06dc13281d703da021c0158c87008e07442d28033045a07ec221929325960f940218c451f4e)) (q (ReplayFast.packedGroup 6 0x1a6c21685d30a0a284438f42318402150c0168771062e159c27c909b250215941ea823102de0e6428684cb0a864a0484d83bf0aa6098c32383710b062e6437f810b0fc2168a1ccc54309f215941ea83db2502426c42d855313aa285429e8399144a49c4371870b207a1cac3f043999052278c08593c91ff90dc62a1859a846300b42b3874f10b6080410fc77102de087a100c16906e208c43c582010a8600b43b88317049e12ac32886ff0ece129484d928102de143a1b8c1690f161d3c2a18af9089a08c41008771062e093c255816f13264dc443e885d0d02264431c8371131d08c60b79189040300b418b856709f2216c84d820120661dc42e68399239209642ae4201805a150c2b3885b20661dc418b8845104e08c4100482784b24a04413837f0fda1dac0b78a1e908b05bc5174827867a05bc4f247d9868645b23b3c05500b2400a2b3c567002e12922b3c4a50ace001c00a80530da90b5616a837e8ecb1e2c500454da232215a096c12d0a9908965fb872704491d165f28b5123ce256239ecbf7104e2d522e4cb4f108a2f6221ecbb9175a46cc8058bae844b2fdc4ac876517cd07863a6845f0fb103d607a845f13f500b63c4802c81472d441698b82805b089405185c9005a1e2c0f08a01239a18bc3b341e1844a10f405185c9005a150c3c587710aa60cb481991cd0c5e2be43518753089a15843a2873d0a864a040f0481b825a43a23bdc9ab1705028e112802d0f161dc418b91cd01462ffc5f08a8d0f12300439391f310ea411481f881a81471e243b8878b044a10f42a1802d15f21dec94087410c5e4734051873d140608943c591cd0ee2078618b81e113ee27e44fe86592146370a422c8071701209e4ac8b870a7a201c544477b889a18bc8e687410e7a03d23b2c63b172e196205bc9ab129d00b621e82250f160c5c19680b716b21d9454685c9206600b23b2c78918022ffc3b88827266e211205bc7710f16089421e8789065a150c57c844d09f64c442a980b70b9240cc35187450ea72d6c9ba8a028d471a8c50247458c3a0cb48198135062e1d343a2873d0e4e27ec4ed8681211e226a05bc771044a1e2427d93110a862be42268317016e03d43c78771044a1e2427d93110a862be42268317016e03d430e87530e9a028a3a9c78b087a0cb409a84fb0a86154c3a2873c8e9b1c9c30e877b0e9a215c42c880f208a21dc3a99365097e141429d842d17cd1a8e5ae82d3171d03d65028a03131627ec12d86a2816f4c442a1909b024a03d48a593371092300c5eb8bf5151e2fb45c6876509ce0eac05286f7016d212608e80eb01b6452c092933702a621244a98b5d17b22fdc85a84e707fa4c9c392935090931c9c41f8b5317ce20845e7483f8e4e1a0442b90450466226c0528a688f1f0594547473d828e338221ec7890f1e04bc112878b0e7a30044a5894d0ee2154c18b832d17fe2d6427d8147087a28048f38bf323760bdc889478f8f161cf41128a8d0a862be4a0c814709f62ffc6008771062e209c99b925d1402106c3c7482796b22fcc582853b23ce408450088751a8e411483c89e29037278c6a388448ffb479c5ac47f5a1923f4a3bdc63b0ef51f665a991e717cd0d3e1a7834d148d1f566018b5d17ee2f9433a8bd88f7318ec5a98bdb150e2e143dc8bec8fa328dc56e8ac9159e2b144d58ade8f8329548f38a888f7314f4403479d86ea038a3ccca3702ca268a3c7d1cd1a591dee4fd8be716a6479c5f647318e6248ec5c74767828e34b239ec73d0f1609aa3b2ca8f06aa2e323b1c53b100d1d4698693648e7b08943c5873c8e8b125c8f4473d8a862be439e8741828e0472398c92d0e611cf612d8d15028e50646d38f0b02221874501473b98e246ba398d20f14d11cae08589e28e1b11c4034826b1a350dc60b4899b0a1e1964940887f24220b0640682c0844b08941b887890e1a0adc0b789d88e1b08941b887891925089639584fb2246089234ec12f0216056c04f8799138518fe0858f071f86056a112c5430e5608943c48af9089a13ec38683710ee21a7498887310e7a1b9c98e887f10fa209442e90f912da288431f89c28e631cac3b8822506e21c343c4869d065a0c5c39882590c3a40cc39d82cf21060ce40b789c28e63150c57c86e3083649da34ec543062e1a74398874125021cf49b8887f101a209487c88a114411d0639e86e70e8242843a247418dce43e44738a0c8e7b05bc513469d865a150c57c844d09f604bc2a9831703c24a0487b82590c3a1cc439e874510fe21f4406885d0d3a174c0a9854f058222841f9838912ce23cc9dd8ff48e7b1b8c0a38c528e7705bc4f3473182de2862395c72b27ea089499b93f70e1a0dc43b88731090605a45548a9526e21b9c43f88251602036c08e4731a7ea11349fb854302d22a74554861d0dce153c40583f5152a4a04551472b8f120dc438ac16f02d2266a386c3710f161c3427e93f702d2448c559470d86e21e2c353c7890d4d1bd60fa86a782de28c231cc54308f22be21b8c32d044a1e2c27d8771062e0dc48198639056e0e6412c861d0abb05bc4e282eb067a221c63588770aba196498889cc8c7313ec89185cd89f61dc42e6903304c605bc323861d0d4e277c6358681065e215c31c91ae8d4f40cc98889dd23e621d48228899136118e604f82328b9b40cc31b4371844a) (ReplayFast.packedGroup 6 0x150c01687710aa60c5c047878b025a1234100821f0e6208940e28233028608fc118861b0cb21cf42e48875208a202c83c86e7167d08fe52a8a83151214fc5464233976e2d6c5c6881b151d0806246812f22061d64100412d8f16023c03e80f5036a150c0168771062e01e49408259046a1f44398812d044b300c5fb8b5d171e2a445dc81430fd104b60e28731025a4bec11282310c3619643dc83ac84632ed45ac89ab13c508965438a8d04c23402096cbb717fe2fd45f6812d151d07165f18be516a22a143bd8bac811f01f49fa80f5089a13f40da87710f16023c23e81c504620c5c8e6844d1fae08941198143046a172439e838b1016441437388870faa41e459f423382862f945e6895916a21c9c403882121da2e0a118d1cd17ea2f5c5f18539071616dc40585d3028e1b8c8554225950a29545418a890cea2a3a0e2d1cd17fe2f845ea8bf3160a202a047c1b501ea1e2c8e6862f00fa4fd42a1802d0aa6123403c8077284209bc6518cb7028e438c04e82f705f6021c80f88a91ad22d4c0528a5480fb03d404781b50a8600b43b8831713f2281427d87651406196443f887d101a21740e291c10a7a21c407a808f036a27e42a1802d0ee2103c03e8954838b06d40478a0514061d9404781b501ea27e44fe83170ee2196443f882513921b9c47389f708d6150c940874c81eb1e240e280f507324fd20f1c0591ffd071618b8771036a1e2c0e280f527ea120c23c81e3089a00b40328235044a300c5fb8b5d17de096c9b880a510fe1e8c0674225a7ea11e4112861d029e20fc5f38b530ec62e12112d3f508f211340328bed04b60294119879f019d078e5ff8c0117aa2d645f98beb0e4e139c41084930756036c8a9904f13c503d604781b50eca07140a787710c7203d20e2c08f036a00b40e293f507320c5c3b881b50f1600b404781c527ea11e411f837b151d078606d9036838b0b1c4c5408f82ca1e2418b8771036a07140f081e315220dc40478a8523d647cc43e885d10fe20342058a8708d6150c278802d10e2043c12d8a67249a01f694083f30c6a01f487885c283c7150c278802d021e159c57c83db046107861b8878b038a023c08781b50a8600b43b88a8d16b22f842b38af9250211341ed8beb24e20fd4371854e838b1e241b8808f0f16043c0da8543005a1dc418b83cf0e8a159c57c9281089a0714112810f03c22d740f18bee838b30043fe8bf2828714ec0e2408f821e06d42a1802d0aa60b1c3c484fb07aa125c4388863213601f48788015002e01643b38fff0e161bfc629814315d6433c3988365243e35ec0b2808e87ab1e24016810f058e0dc40da8771062e05941e7c7c115210dee5468a9115122a1c30e853b0ea21a021b8c1b506e22f8c3c58bff021e1e3c0da8789180611ac2a1802d0ee2159c1bd92810a0e2fb431d900b10ae25521bdc1b51806150c01687710ace4a045f683f50c7621821b8c02d021e0b1c0da878e858f426c2b341079e0e20f408341b58f1206d2100d0b904024de41b14259a792449a100c0ff091a40dc8ac903a836b0cb40da878b040200b412c82c706f60dc431793f5089a05a41318ab5153a18741e78079221a2a5433a8aa8879f09bc6518a3f0312383a1bdc2c704b21e2c0da93f5040200b43b8863907320dc40a9909b00ca05a41318ab5155223345518a9526e21b9c273861d10fe0f3c41285d5160228fc06d807500de413407e90d686e305a455942c784b2080464942598f1606d49fa82010a8600b485c80ff224e0adc81982f700a62ceca0b93c922b2458481b8925059e329a11fd127005a18e49e441b584021c540da82010a8600b43b883170ace426c940823f04b205bc4fa89d91432288413191990d3a22044f387f106624fba12cc78b04021a9a11fc543005a159c940909b036a1e2c10087710dea05bc50c8a2112ea270a118c14724b906d610081b483c71b9c0f1421f8dfe040c9bc904f06f64bb40a182c70c2e10b2100c3170ee200b4100821f0f1608fc0a384fd26224fd42a19281250a11342a9904f0066027420080872532048487184df0e4a112c31a823107aa0dc44b6908f0ead08fe0a3825904024fd4016878b047e12341ed91df07c601dc0a9874f09fa0484854871f0e7232142a1906c84b3051c3c58201005a4fd411f848d00f2095c137862f07b6477c03b821f0a861dc42a98317209e08c41ea83710c3a096465b82f721c508fe11f832c892305a4458437b80ae0deca0f442d8a621b7c971423f828e0c5c3b88201043e1e2c84d823f27ea0e6424881530f160804827821f0ee20c5c21683d489231c9c3a78343068229041b88a49149650d4827442d826a4fd427e85430aa6104ca0c842d05ee4a5c298442da7ea04d42a18413005a00cc30e84fd0aa60964668826f1d7a077c298806f0242392c74e8f7305f603f47ae8f4f21ad0f5631b849084b3096430e8f208733106c8ef437186860cf4529865d13c508fe100878b043e1dc418b8231046b051c8274231847e08d210fcfd704031d3c0168771062e0804118878b049e087c0b784ab02d21c9c27d85430aca11340328989066e098c32386490dfe0dc44c7850f23324a0443a887f131a41144028755097212fc1e68389240a49743b390da86e31bfc131833709f64c4484d8991131a259431d876b0756222c42b8875102a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c3bb872706fe0b5c3f64349859e0d2448f434386860cf419b88c3123e40cc49542d7a08a410c4ce816f1145094e4638edf1b1d046e0c1817f04a600b47528253005a05fc0c18d63023606040c2835111ea150c81585870af2159416b909086a3094c016817f0306358c0c2829306a205041b2435182fe0614145c50505150d2616e93791145094e4a2897712e61ddc484858b02fe15e40c2825306a224ec37880ed11460b740c181811d8e3a2c787821b843623a2129c18302fe06040c284990f1a23043578711002e358a08dc373005a25144bb811b059e25cc175888f0fe21ddc18b8349065e060c0c28ca504a612621b9c17f0306358c0c2811b05260d241588373128a0b3c75241d7864e075a1b9c5d906cb150c2c3801f001a15e40a68c8d190a18cc16bc41f06e5046e1a482b102fe0604484891511f21764016857705ae31cc44b88d1056e13f48af90410956361c86a81ef11620d943b8890511fa244408d870f24a2124c27385210752454a2bbc02d030605fc75243498692242447c802d06dd0d260bf8185069200b44a28977028e31fa1a4c36f03060614186817f124e254c139834918c63d1c14d8e1a893305fc0c088d918c21e3223dc20f1c3d114622889d502de2d62228c451056e2982228c16916b1110e080870b283e0492219c543005a46921eac6f70d350e1e28d91b0870b23041db871e870739947cd41538c2a0f52007c00f070e0e141c1810d02a50e1e0b8800f801e227c0a98383021a05d4452438582de25221c1c5850aee18ac00793b916c20e0c219889e87074ee45b08175124102be10b8e1480431c544628eb7041e3cfa00ec37905a9005e0a387ac801f005c0a985551eae003c1c38499070a00742bb93b9070600843c4916b0f9602bc4a8844b1fc6114420e87610eba14c44bf8145032a09ac19d8e0680434ee41c183850a06054c2aa84990b9a03fc271870b056e16240a985551eae0084140800f0aee40dc0ca814705250e0e9dc81530aaa003c2c28499070a00742bf85770b1a17343a283830cc24d040279037032a051c6b14383a772054c23d896302a64ee423d84430a060e0c2bb844723be19623a2d3b904d6054c23d84430d4a258a2e6c1530b9a11ec4a8458d8e964ee41c2815322d61d3400b801d0f9602bc2818f43112a16142c4858d0afe15dc3a2890f116638c46b5474d848a22523a5d3b902a60e148b5826a8e8b4ee43e5895102a6005c00e80af1fc60e148b585031e8611440a985890aaa3d5c0108281001e126400e8577009e06546b1873d828e33ea39dc3fb0bba109a19fc33f148a2c4c1a18b0e867f1cec19f922a8e772a041a08a7a8e730cd41998a50873b00f4171839d20351cc68d29427056d168619385a08e5714dc95747258c66106c8e2468984821a243764715918a081c10a8ef887bb0f4c1ee84e28dfb4f9c37e8e6b041e37fa37ec20b042e3be237ac0ed23491a0e22f845b17a913162628f2d1e6a19c479b44c5898a1a0c33b8f3a898b131479746ed9f7219fc3458fc48d1319e43488fbc8cfb19f43448fc482f3167c0bc4695841e355a077c4f701dd18ee60d8f048a7f21345bb40ef81de4c1a229c4530a7e18ec42b86948a0b36bc282829d050e3602230c461137d1b9627e864720751b7e09a83108dbb459c31e825118b51a9e394936e8d3b186c235835304a218f437b8f508d370d4c45b468184a218f41ea45b788e616da1cdc39b208119d62fc94391b0e01e402291ac8cbf15f42f486fd280d19763418f1684fb0a4c13e82bc8cb330743904651853a3762324c0732581191e0378b6c8c8711bc8f245838b0629d2299c5350a662562316c1990c590e6e076839b0c85185e13983211eb517562ea81710c2d17562ea8a2a8c831ca432046438ff23fa2320c32122b518e616a8f9a8c6f0b547ad41a7864248220d2c1a7248e06942b886fd147118b66c98ddc8c2f059455645d582d6266207cc0f906aa41ac83c42d985b20d4c3ee912c8b9b23b45d345cb85020a4a2e2d253084d048e36990170b8a048a2e4c6050cbd171600987908817092473b41a9881606a22e1c26104a22ada002c643000916de31e85c48b47503c59491368803140c2f9918100ee01c401180ab080243622cfc46f269d166e22e8bea8b071c3c84e44c58cda3cc21d7c559245a41740d240fb9fb61b72002c641000a03ec1d784c48a8b13d42658b6b0a89158e3ba8b8e8abb18b44a9454f86ba12f625e873b1f6914fe2298e208a731dcc34041918cee0642287c0390b3d14362f488228a0f4b7c2b145058536238a278c5930f8d135e0ed879689971be437644ab805a412a224c4230891128e26990ce85971bf4165442d8546337a207cddf0dc9102e37e881087eb0c9c813409389ae024a1f9c31912010f563bf8fca805700ac78f42d58ee200aa129c25305a90f3e1a9902e875b11745ed43ab8b961b2a1a7c337069d0e660b8817514050bbe284850705dd0dee272921286e31524258905a858f0d7c85c42c182e62662137c16f145508fe01683468467188c29e874a844b49f45f8421f8ee61962100c53d040100b6016903884030e2c27386e7230e128a0e2c2c110fd06d637f8103059104b65ec877317ad03d63c08a32811f2dfc398407d80b62812016c78901ea01f4886807d27ea113427e80f5036a) (ReplayFast.packedGroup 6 0x4b1412384c7194e0b741678147145240a44f142478df6155c2a4813517f2503425882e906ba418467180fb06e2042c16540a784d615245fc8c3f0652086409a92f71666009c6558ca90f1a1ccc2589009185e3ed40538906843311445fc8bc506362ccc19992f7065a086416a837f059e091c4f142e982d22aaa123cbc517f24bdc5998325187e0cb439482d504320dfc12382dd15e228a47f6904f20fa303c06d8821186d08665fc8325065a0b545e28c3f166607e497b87ed0fde1f943e4887705de0ba483f829704311e5e3b88b7d18891e561188bf906ab05ac3b5423188a2006c3b58771005a150c9fa93f70e4a11340b48c0117fe2fcc373853b0f2a278c1188355225a201c09a8887111605342f0881501b612a42538b01096e2f5484d847d17c22fac20392cc8f2b4fdc60087270e4a2fcc9fa904f01b60cac29d86e7089a4c9c3a38821096e21d45ea880f213611f45f092cf17d51e4618f832b17951dee81b879511251dae3c880ff209a1dec3b58bf90f220adc00d91270ee2036c07580e701da1d445f98beb08ba495c41985e11fce2ffa3b5c79127ee1daa3cac0eb01ce014c3a891b68f231dec54641b9813606e23bdc77b0f224fdc0ba8aaa8f23140c8169127010e006c2d0805322451dee3bd876b15651e2600d85a08e4b00b493e91df01da0e6c39293b48f031c9c19393808ef71dc43bd8a4f06821e042288ab1209e1c9c193907d01b64e0455347818ef61d3c4f18a4f0ee211443c081350f1a2ac4016882920822a9a3c0c9e308a20b3c37b8a7f284a45dc18c87e68ef71d3c3b5d12700361e3421984fd01d6039c3a893c92245115622a88b7097e2c9a00fc0ff0ab2014c93f815b1eb2007c43741398272008a102c0a90ed6081c1028c748ed732a41058c6e89430ddc250820912f23e223b3c03b0282219c8714765841e3aa23b1c7650ec63cd23b2c207042a3bc23b1c20f1d5d1d66045804f24951b9616a8fa08397052496e41159f2238ec1098f1480db04540e5924100d918463088588801f003c372439b801e0e6a3a8c00f23a1100600784008a8b003c2a24107801e041a31fc00f0c7d07b600781ec8baf003c2eb41b9801e06e21c8c00f07210fde00783f68dab003c36a474d801e44f23a5c00f22d1128e00784a28e93003c7e14745801e2ef239bc00f15a91c0600787008e2b003ca2446f5801e504a34dc00f27f1036600780d88bcb003c2f24661801e4d0a319c00f0e6d0e5e00783968c57003c83740d5801e035230ac00f216917b600792a48bb3003c895413d801e04f22eac00f2375058600781608b9b003c89945a1801e40ea2c7c00f1fd116360078ff48b17003c7fb4589801e163a011c00f0045161e4048dc288c31184518458585e60bc465045798af24c922bfc57f1cc2082c778457f842e083c6fb45778ec2373a282c20f1d55136e016878c84fb0af401d800f00360af414980d70a0a03cc13e8fcd0e6a151c26d813511e615dc95284cf2396105c925457789b61354046452193420b4416d82df13b5141600d827d057a0a4c7e6873502921266007906c869f0d3c9958a90892340cc43643f38b5a4dda1e9c5030e3d0dce04c809b06cb003c3fa4351a1524e4a0aad1af117e05547ec434da3520bc48334349801e507431585870c0a41ea1a1d2c314550cde78183230ba90cd6007801b01c606342b987fa861b17b43a442d789ea497c86083d30d0d0b361528dfc84e732fc1508c648483090414a82a11e96083475c42419b2a08346cc82891b2d086e2078d3c83033ef4776820d1cb9010e7238fa9041a3b6200fc6fb0dfe0d8a00dc01f0036010c0b8889c8087090400f8503129e23e400d855b1296010c10d88bb08e640b406d81808483007c281894f11f2006c2c5817f0af20614120902d01b603b449f86f10dce3f9c1499035062e21ec49e879512a5090600f88bb043705ac00d418181da24fc09bd2571fca3f9a08dc6e70ca502de1028d8e803f05d400dc183030a006c05b801f12120d440b488c319c6046c19682d48237007c0c28183003602dc48481691186338c495811b123e09cc0c0813704c625bc3c38ebf04363a1209bc01f030a060c00d80b7121205a44618ce3125625cc08d891f06621ca41a8834905da0dfc28487ef10ee24c482c896b0dc613d43ca917312dd046e3838181030a0d7c08582cc816f251400fd37d00370b5c00d801f0ee2457c47c802d23b204da00fc01b02360b5c19a801f117623e405b8135061a090209bc58b0af21bc409b8db8861b23e4016817f030a410464440b7917602dc493424182ca227205bc165113a02dc48c401f91f200b400f800d0866323412086c127ea18cc09b42419296161c0bf8581030a237433088028037046c16b830d066a0cdc120801f001a006c00a834302d205bc448915f0ee24de446488b5059e16821a1c11b05ae124419bc337056e05bc44b4337803e00342198c8d066e505c3194337805a05fc0c28c88866b0b5c19a89530a862454016817f030a05bc45686f519110cd6466816912a50c3616b802d03060614197830d066e24544a9892f07e60cd449193eb11990cde0c1818505ae00b4197830d066e249c1a688dc866f060c0c2802d065e0c341a0833711b50b5e4a2897706860b5a1a8c32712e50b5e4bb811b048224244a2834912e6)) (q (ReplayFast.packedGroup 6 0x3a24251c4a30e3d1a4e3e991748c6718cc34946959ab61e4c10b869486fb0df4377820f042e37d2377ceeb0416396a36ecce7041e33d234ac6951ab515fe77a8f9d0416399a1ffd249026a0ffa06ac0d50865066e04b819a887f15fc21f46c386560ada04ac09721ca02540fe4669a36a3c42300c6011bd518ce319820f0416392a319cdf3042e3b6a309c03300760472308c4231ed909ce2d6842304e510c68de8b4a856f10c415b940116ad18068dc802088630adc21845e58dde49f215bc55b056e4f0a218d40108624f0a15bc2b70bc917fe194831b169917962ad81712781170610291b90a150ffe0a6803b189d07b61ff849709e64ad4384870303da1794439459b803618ca16ec67705b9054e3bf81528b2b1dcc36e42b583820ad221bc183086d128e26c84a28ac70da488445418e4e0c9c818452b80360352285c0a90a16081c1078cb68a1732a41048cc2811f023c26243ab8b8e0eaa26fc3c3079634241058cee82c7058c26f8def042e3b0a26fc20b041e38ba261c4c318de31ec10a8c748987130c1088217196d130e6618213195112967a280a91986083463a449989323cba0bdc4a5098605ec67444c38426085467544a59a3e33d41088d368933085c705417b842e345a042c603010a05ea09ec13d0625122e5c7816914f110e66598cb50a6110de2e0861088531bfc1e944038d7e1f221fbc7ad028e15021cec0170525078e12d83bf021e11e438684a500a6078a1b9c86d230a512a16fc3dd005a0b6c16f8e34862b2e342b18b88855f2a2c3ba8a90855b1e1c380429981d61684a0f871484e71b6c7b642538ab2498a121c27318f1090682b8a028457094c7128f61055a36ea0d6c02d17f60f740168bb313fe2e241578bf082ab05e40aa8dc482f311a423580a682ab05e40aa933b030311cc5f0415582aa166a0bcc0a717be4cec0aa415f805a184c51d415588e6117c5f44145805a2a640b48bde804b00943e0801b07ba00b430c814b068e0474854806f00ea01e40f2904f209a0f4c26184df01fa126443680230a564b14196808b0132021c3c682f7048238349738db502f205a452187bf1c510096012826a8093029c021c17103f1009619681450296156400d802d206600948938ffd02be133c26a84df09c20cbc1ae82f7222602341fb809b00921914311804280930124311895902aa05c40ba89f882ab0f7401683170486479c6134049805a010e1cc8bfb02de090a012c0870532027401e8033007e492c819814b0f8200940f981ad0ae215f47b6402585321ffc2148087013a00f4019803f004a052c925834d206619ac0a287c1035e0f741ce843906e6010c0aa8315080610dc140857d035a0124106818104560ab477d848b1ce508ae6d0848b1b21060668882ad19b901262ca804919ee33cc6778cf108120b72024c6010c3217fc115850b1cae06040248e628bff37a46f38de50093102402445959bf6339c6ed848b8bfe08e4285439d87ba0bec6e44043869a40cc1ee861906e6055418a8403086e0a04021857d035a0e747278e491be633b46f18e4d0b2a06421cec20d1b3a0ab476e437391d60f7214cc087069a40cc0a2814b0ab21f0400d83dd06e6026c197835d05ee0bc417981590ea24f24245830f073a213420d882d098e125c05488472282083414c439d87ba00b430c81f305c6038c1ce85710ae619a4361839902e21f1c27286e7115e05d44ed8e35140a1bdc064872a8f8f05d44fe46c3805a090c3e386c30f931b0438d46c387ba037401683170d860fac3b8919302de2fec4728bfc8f8f05bc5f84243805a28ac4ff824313c11f062fa826a8f73264c0b98aa489b71abc26d47a387ba0c5c96a42c9a6d60b221bac03706ea06523b2c5dd0b5e18c2121c3dd005a26f4516824305d61ddc44787f127e11a2637d914e87bb00b43448b570eca297a1d2c5b3074a14441ee465f8ae2197a3cfcb7116ad1d96016868908622d5a2a6c45f0a9a14e23a4c53b20411bb629b89688d131a243a486ed0d11017e07884970bda1b5402f83f68e930adc0b889c88ddb05cc15b802d27811a2601693c2898b13143448f21040e3b6a344c2150ec913167be8ec904123c4225ecf211cfa08ac75844618b6204fa21cc09705e605521b8c4c50d121a1437643418d661adc38d4333909a109a177c2d519950b762cb83c30b764cfa165cbed0dce2f9a0fcca0103f200b417441f985de0b744cb82cb14622804199835d137e40144f881f9249209ac753433394020bbc16e8997059628c445390ad097a0dcc4f189f10c5e47741988f7c85df28bc1948a0085d305d405341bf837e39e216ec16914010b2e50082cb02d2265a165ca2f14020b2c4f89005137e40cc4f1833d0eee478444787f127e21142165c2cb0e9e029c09788a70866035417283630216056c043803b0a8600b42ac8a010dfe13ec5178af921220c741a582dd00461d2402f8461198e138a16ec49d003210e41fb40e98866042c7fe80e901e2021c801805f00450b2e0ba8a00848f021c2d042318462457a10cc2d51ee1029e0538c9d0c5e2fe410c92f704d605a40b78aab14521e5c3b58f3e814f2fe410c92f7166609ac0538451048e0b2c6208c4506823c8c1788e1285972fe410c8b331a52278c19c816915564e9c3cb835d1ca1091e053826b08a22fe410c92f70f1a) (ReplayFast.packedGroup 6 0x50e456c83dd0ab2140c3c382c717122c7413682d1081503661ee802d11fe2fc437380ff17a6139c06c9071176624c43d1887f01b6209448988e717bd036601688ff17e22f4c27383dd0dce0c5c5fe81e1036d01de151801b031e0f7401683170ee214dc03b80d9217223fc197837b023e1e1c0e281b52066170497d859f0e2a1d1a0dad0b9065e23fc29b81b503da2f645328b8083db11bc8f288330bc207848ca41b586f614dc0da41c586f614dc37186e7085206d65fb8b8717a21c9c37b8acc823f01dc06c88ff06f603fc15183dd005a1dc43c68795269a41c41548bb10c3a18a206cc0d90f0e1dc415180770f2a4d340b5853707ba2a0c154846d151220cc93e88770dc64c7206cc077054614dc18b877101b249f4371816b15062a44237927323c903660b583dd062e2a0c3f2846f102e479203bc2a30a06006c0c783dd005a0c5c3b8816b01b2047c534810308521bfc6a3807100ee01e494181b50f1a0c24076854723be4c640f682d70a1e2a1433d8242836b01dc15187710aae1e1c3b5847305522a24076854726320b5a08fc0d902d60a8c1ee802d217223fc08f8787058e42243b0876b170e2de40aa8c8e823f23fc06c82a3031e0f7401683170ee21e3408f81b527da2e1c5c793a50e9106d607f943911fe42e40d4c50306c610a482786d327d206a40da411f803611a422e832d025e4fb45c18b850a920e5a06cc16b054614dc281801b031e0f7401683170ee20b343c681c5025e42e407f88ff065e50e406c846908ba047c393912d110e21dc3a382cb08020cb4073834c823f006c5f28bef0a920e5c19640d9a1720cbc89380ff00360f741b48831106641142f0912d17ee1b9c82b91951772036c17880d9023d0da629b92570a962fdc56b84bb225a0b4444487db10a62c6a0e2c53707ba0c5c548830924fa477c98c86e307122a14810846903890c2654487e50dce21fc41b882524ae26ec22e838910e62a1a166c16b05461dc42ab87870ed611cc154832d026a1ccc14b908915110aa61ee9257106621dc9b842a3805a3f5c918429781da13dc889428f8c2a047a123c7b91511063e3888813028e063a120c1350a921d320c7c18f0f5a0f72118c3dd005a27a44fe824113fd063e0c7870f0e2e1c4419682f905e21a24223828f031e1e1c135418f805a091c26d8711005a0cb417c878d0bd617d40c78230851f1e74118428d8022004c9c442478d7a1e32118c3dd028e326c1668c348147028c4fc4195856e1142092c7270c36114a083c2a3051a0fda047c40f21a101d60a3802480b3016414782971d31016674082a91d05007e0bf81831ac5003e2a1900122be1dc49fa93f700361c941188075001e023c0378057200e007c37f870f024a0634460401fa7ee150c800801b046201d4007808f00de170c8af93f5200e015c0388059003e4b94392877109fa154c220852518ba487c988844b020e373c37583850249023e00d8613011e163c2d084aa80eb006c27e8553224a04742b6808f0531003e00d801f0a8640049fb802d001e04d41b3836f04da01bc03a858e801f00b400d801f22be4fd427e93f70aa612ac04785a1001e015c803836f06d20c2408381b50532107c85d850a811f006c00f8099020e023a00fc4fd27ee04bc21990b7224650ac00f8246824b2b7c5628add15ae2b249b883cf156d023e2a190010c5e0654892801b09fa4fdc016855322460474092856d01d6040414c858f0116023a0cac543200218bc00d872527ea13f49fb802d04d60ffc01e818d032a0dd433a806f1b9e1384854848d0b1e16848ac808f25da13321ffc543005a0ffc6b141078a86400427e802d1a8e1bfc9728107011618bc1ba826b1ac5041e2a1801b1a8e413c07386ff0206200c392900122be4fd427e85530b42003c14c81070e060164a168525091a112c2bb86eb26ee21e2047c36904d6158c0474499976605ac53d421183b648d208ac115093208541088e5a8d071a0c5f58471179d202e5b58588873749f48ef839b2769201698d8346900703ac82741f5829607d419647fd829a46fc2c742ad8aae16b4156912085170a2c15b46dd91f61b7410b820b1a1d1fee37f84fb0e41172e3e485cb056d0bbe1778c81042e335a3fcc3250fc11fd60b48175147515fe16a8e3b0d823912260c4c10afd1fa65f891e717f51f9e5fe816b1521122e016848b250e2e222cfc59f1c851f965488749151105f67cb817d1f111f86195934885170a2c6d741bf9a2e06fc78247dd9e26345c78b817d1cf11d2637387488fab014c01147d38a5211042c747d1820607b494d45c18216440c82791590b41134e26984c70f390c4624b83a70a15038e42680e283bb07743ef42818a52149c24d849d06220c4c1ac828081c7134426380e324c23af41f640e3807a134426380e307da17e49d640e381c64d5c0bf8fa709aa06342e080791ffa08fa071c17f093a131c01e818d01c616ac968872a8f970e741ee47c98f26035c14982b687ef0fdc70b468d9bd624dc34691aa8f8f33cc1058d0c8f8302a41038cae8667463419947bf8d2219dc4a08f1b041638423c9c2bd056d0c0e182830310cd1dd67628efd1c651d6e04d872b8132008a38ac87f106e478a386c5a10a06191a384d1a90ea20582381d3e90b41133626684dd0c8e1d6c22547019aa234d41078d0c8ddf))) (q (q (ReplayFast.packedGroup 6 0xa541f993691bbe34f464186d910cd0a5613282df01b6002c03b83dd005a01d47358347052a0d34819886d1ebd0b7e06d807707ba0b043d942c981b62e7406d801b05920bc42ea823e8593497c1718547092e04d403b83dd190620b4005801b005a0bdc2ea8346811f103c2d682c9011d0b5e04980771b3e0b5c73642d98066021c3ea42c985924dda16bc09300ee367c6d28b6285a72384347867c855b0ab47e48fc70ce63ce2166c5590aae0d9a0aec5eb26ee173a049d24902ba025c92482ff05fa0b344798092859b156411f40dd87ba00b400585d101ba0b2e71a8fef0eee1df451542c9803601dc26584f510150b0603b833482bb057417c87ca82bb204c03b823f0e320bf4179815c847f002c11f42bf97520c52156c7b11e7e19b43428f4085573c544cf8f1a85470a8c3c2879e84e736ac6d482171afd062620d834482bf17d432c85b5226d048e35c86b710a904767bd82ab1b8d01fe7298cf080ab15d42be85fa802f00b416f82368017015403b800b2876040c84986ff002e0ab42818d4723be0f7c01c812325560b22005c017055a0154436800b250609fc03b82f117163f5c1ee802d04ca057c11b811d00fe0624701415f84fe0994436800b25060be48c2807707ba45bc0a582731b3e0624016815f02ea47e208ec2bf07b901fe01682c080ab051c03b82cb023a413440e805500fd0b2e3a08017055a0edc1ee826528461cf200bc0770e360f7415687df002e01dc9c986f92116305c7e6904c8583095411b42bf85b60b4424542ad80ee051c1a88147023a01dc0a382ad00ee36dc0a3850307ba0afc89d902906e624ec67d802d05c10afe0a390a8855b50bc40e42a9849a3112144d08722222aba126c77117160cb4126427186ca0d1a126c77105121da4138824d02fe1da4397876d0c1a1cdc0c6424d8a5e146c12642a396b61dfc5ab4297976a2ffc190819485131dc43b684470ed214bc293851b00360ab438d42718ee21da43b6860d17163f3c9be82d50ee22e2c319836d048f1f845a3832316b5090e3c8819483771dc411b8c4503761b3211ad0111af908ce47884c3009d08c61958194844b315410a8c4a83eb145c02981b8836f3ab41078f14835b06dc0d641ed840e343a0f0c1e10d1619720f0cf8f0d0a3c520e2cf191f2e19e47ce41ada69606b479e41b7a69608541038ef6835b083c75a41a9848e05ac0b28a22832f15242e2418f8d5e1a841dd8744812722f48ba407780ee024c11f4145973a0f74016814502d2091c37382c1155905160b386e7028a091a0acc55521e905164ad8bf0820f05c40ba89a28127024c19640fb8cf62f7a049d03301f60514049802d17fa1dc403b817102b1024e3b8807701f605140ac81710ee201dc04980fb020e05140c7802d02b206a42a384f507ba2e245fd80f70dee14fc58e835323c20b644448ad90fb64e3415f819704e207bc35b8147004b009496441a987ba00b418b81710fd105661ee831713b6280c50281a9140a280c01689ff13b60c5c0ac912d110e223443b88370c8614dc49e93650dc6188c2574145820e00b407d80770ee205140b78175145905160b78145005a0e645154145805a0c5c393817513c2410c19e860e820f00b407d8077031e1dc40a2810702ab05d4382410787ba0c5c3a986a302aa276c08381a993fa1d2443a904523c226d2083c6a30ea605544ed86f7005a27fc39383dd062e13d40d48755110e21dc49e86e30e3e472c5ce86f91f9a213408341a993b605661a989b482ab0f7401682d302e22e220a2d3eb06b20cb207dc787012700b43c680931eea0cb2049c02d01264b143c6409381260564085802d0f1a1bec3b7801b18e203ec0a2870881f70cb407d8ce2828b026c0fa4093828e024a08fc14503f1024e049811f005a1e34838807707ba1dc47e9835f0ec206b4489853302aa08c427681450a9620cc2f0887703520e641ee831721f246745d841a992b243e45f14145976a2ffc3208bf2812700b43c6812f0df615642a386871fa61d7c049411f805a1e3403b877102ea047c016826e823f41c40b7802d014e0f7451189ef126222043f8812f005a0c5c7e99115065e1c1498989bc81b3036c353407780ee05a43b880d91fae05143b5811f02ea05a401681a911021fc411a8a7302d20f74016826327e20ce452641a9a6e20f720a2c78701b23f5c0a3816907ba00b40ba904f155a2abc4148a7281b33f5c06c802d251e00b43c685570a06006c24b927d0a8e477c99b844310e2163c962882c823f05a4016810182ea2ab206ccfd7005a036483e928e81b3095c28183dd020249f407685470a7e0dcc67d86b704ca009406c4101805a4a3a06cc3dd209e0dcc9644077854600b403b810101b2155c08f8bf1065a04d43998296823f08d40c782a300ee040406c87871a86127c45e90d1005a029c12d861d06e609ac1ee8f0b05c63c041448e0e82030f7401686e30dce089206cc2a300ee00b45fe872701b22a2c00d83dd062e1dc408f8103020203f45c49079110e21dc1198749028a2fc41cf872a823f01dc0168bfd01b22a2c151850307ba0c5c3b88235171241e444388770e922fc4076812081b301dc151818f07ba00b418b8771217203fc47f832f17e21b9c29d80d92872047c5fe902110ea41148968b89206606a208fc02d00ee03fc3b882a301b2) (ReplayFast.packedGroup 6 0x2c0be8e2b053a38ea0bec00b054e196a0bbc00b15c905ce0b38173078a344c1038d2082e73cac1038ee682cf3ccc1038eee829b002c3348e78828f002c9be8787004d04ee0058fab1e2e06c471e40478016011a025c00b073500de00582c48003002c01b8f190096002c09d80371e3200047ce843b018e4f2469b413b801600dc0b340e1801e07e2028c131004500de00580011f3a0f5c13586ab028d000600580011f2200dc09d80c91a6d00de0058f1904d2000600580011a6e05340638f188003002c028817f02ee00dc00081f521e10006005814d0c6a01440c381e9038a3e5c0be8e9502ee3c640b98ed1044203841df83db0001061e005817d1d2a05dc029814d1e3205cc768822100a200dc0708635043a07ec1df83db1f2e0714000cf890b2e0004202851682fb002c028817f02ee0b6401b8cc3198a076c26b92ab0a0203f464841778016053402881771b663a520bbc00b1aea3c6407080510b7e4e443e29243105e3e5c7b5819d05c63e7a0b9c00b00a200dc0a68f1924863e5c2dd817303b63dac74a81771aea05f47cf819d10861b4411181871efa3d5418093a082fb4d8402841778016014414287c5105e06748238f9e82e7328c028414d80a205cc9ab800b04d6505c0a6417380163b44132800b00a200f409d8d3703ce076474a822f001602ec6ba8087013a05b4202817c82773af402840e1801606bc1328f19027603847cb413b8016074c7b540e18fbe01460b9800b00a203840438d631e32330c66293a11ff21d64391813b2132113c0638d3682e70384028800b04d6505c372848709021ffa0b6c41b007e44020b3cf91019a3c62070c00b1ed605b47cb800b01c234dc02881671f2205cc78c867f032905ce15b83c682db002c02880e11a6e3dac0b38f910cee06520b3c00b1c7e475c150801b1b9a035c16c40e180161162042c00b03710146005805100963c62028c00b0c6a059c69b8d751c7e099404281af03be07ac7ea8e951f2e014411d80e0810b002c0b38d371aea38fc0bb923f04ca3e5c0d781df1ed616642dd8e9523fa1f0c1f8816d089e45bc9258ed10a1e180c0428f8905ca0e04018882b10d61b3c14191d682db002c0d78d751d2a47f43e187f71ed600cc71f8cc3198a101404c841b08263e24018838f072621ac1df849f1cd20a848eb801b1b9a035c36d828310da072c8588023060a4074323416780ca002c6ba80bb1a6d053624386e4829705b40b9876b03f1051e9ca86e4822700dc10881db0ae2064a06ec00b0a9d01860058061232e494c31790d118da081420c86070395018600d800b0b5a465c03080b724a631b4089800b232e31b42d68061016e162436c8767084a18c205bc00b093608140c1860b0b110186005806103a2107c1d58487232e494c6f585e30d9619540f781ba80c3002c8cb85ad24a631b410281130c6203742be85810e161c4c0308099016d01862c0857d00c2063a089c6070c12072a06ec00b232e494c1028c6d0b5a18c420c81cb0db2006c2c440b78bda4da204ac00b1cbe3e541058eee8127002c1838d64800316f400085da811f0cac0b3407780163362016c00b02990096005802d1ac6009400b8fd10d8d00b600580250f26005c00d87c9005a00ec3c5826500ee023c045924922ea025c7fc8c4f026a15cc0a486ee811f002c1be8347011e032436e408f80360b642b38c511ff901de005801707a610a437c85ca80eb14742948135012900b600b871a804b100c0058d630312009493b85030f261f248c140258016005c6b181890b72022c26188f1003e009401d8141029202742518234804b002c3c9401d8016007200bc00b0bea006c3ef87930f92005c38787170d7a23c46b184c3004a002c045814102920a6495040258016178c2f5808b072217d43ef87930076006c3e480230be60adc149828d061623cc93b84170b51005e00585f50fbe005c80784cb0dfe172a00bc00b0bea1f7c3c9803b002e002c3e487930b962dcc079401780161e4c01d87c9182e03ca005c00b05c60b02005c32d0016009403a809307ba00b400b8c9b028e161461a8113049a0b2a00bc02d0fd6051c012814b00ea024c03b83dd002e023c2598775085a02dc6c18b7d01b9023e00d802d1bbe086c04d809905ea09c200bc147026a006c03b8017045a143404785110b1a219c10d408f80ea01dc1ee802d11d644dc154401780ea01dc1ee80171a521482012c23f028e0cb403a8077005a1e5c1a68265004a124489b4025811e00941ee408f80ea01dc016808f188a08b41a4408f865a099400d80770d661ae435283410b5a245c2c6822b011e132426c8720811f00b403a800b0596377c09a801b00ee0f7410d840f011e152425885450bae16440348295040642c46da4295805a05bc2cf422b8b5a01dc2ef414587923bca03ac075065902de371800b028901d60a38075052a04d4049807707ba368c6338c691b1e08346eb814b0bba02dc318886705f61cd4308822a816f01dc14a80931b4601d46c7820d1bae0f742d687b280eb02dc14a8077028e06348dc80751bad02de0a380b7052a024c03b8da3192e36b205bc295012601dc0a38da3016e36b214ac135003601dc1ee80db05920b7c45e829505c60b5c1f993690b5a34f40a58419190615f4315429585be0b8c16482df117a036c09a807707ba)) (q (ReplayFast.packedGroup 6 0x99a0fec423082e108424384b10a62213415b8559016a07f4192921f18be085c62c41fd909a00942ac836f0736022c0ff81fd088622f21b9c2d508050cc603580d8863b0ca4000431990260c4a177c3eb01b10bb60c3910080f301e406c42dd87f206d68a680d981b205bc0da854309f6424457c82ed01b2071c30e832905ba00020e8c41f03a10bb60da800f01b205bc50541b5836a0bb20e3d40101c106d60ba80d8825b440c04240d9838e023c06c812d0b220bbc5eb82ed02e227dc47f824b17a21b9c19581b481b30bbc5eb812d05da42b48198591175605c44fb88ff0496413c06c8bd085df04b418c82ec838f2f5c0e38a83025a0bb418e82ef02e227da177c12f005a04b449982ef224e039c5c082d91a8d0c760e38a8317aa04b40bb82ed0a8e15245e8837b179a474c419887702e227dc177824b170224c419841c7825a05ac176412d825a2a0c007816513ed04b649980d5065e50045ea937d09f62f5c5ec812d063a4c4412d861d18d6071a18ed40117aa4df40968bd917ae2f3418e8b1486bb0c8c0004331a0662eaa18ec5950d3a2eac8198b8085df2f5c177904502ee0bb49a6816b150623fc85c824b17a20cbc82b912d175642245ec42ef85da20c417788ff063305ac54142ef82ee0bb45e88dc524ad0bb65e98319182605a454982ed17220eb450488ff181a0bbc5af42ed97a60bb45dd816920662a4a18ccbd309222f4c1768bbb06ba42e41b942ed97a6124418c8c1317a6023c05382630632304c5af8bd3182210d45c8808f014e0cc418e82d50e524fc417687ef0a1221dc8b94435863242b460943ad82de2f4a18ccbd309222d7c5e98319075a1cb447f8c0d086a21d44988c10886b2f4c893809f12ae203c82290431722413c4018b2501ce1d4421a81c6892305a454943ad97a60dce0b78a0886330b5418c8b5e85df20a460841c7838e302c0078a0702de2f3a0e3c175179d044e178823f038e07040e682e102260b7a0e4c13b05c207241b942dd8d6a506215dcfcf06250a7e75083c91d3d047608e829f0ca1023e37d8787011e44e415d801b011e1e1c37d91310e3a1a6c34f85fd1fa20c4a15dc787011e1bec00d86f50e41055609a838081f703ec23483ac811f4df42818347011e0adc192937d003a140c3c3940302aa08820a3c327262d023e15d8dd30a064df415b808f028d0aee1238146851f006c281828e85472cd400789c082ef0b540bb83250fc20cac3cb923084070b543e687cf0bc21f6c84682bb05224654253873f17f505de1518194815f05dc16e80af04060c7a057c0af25b50b7601580af1e7d00c601882dc8527152409a900910ce0a4c8c28024831f17c42f4858c80ef0fcc03b82ef00c5058e1f98163031e0b520ddc1bb04590aae2c687350bb23de42cd400b80160aaa0d1c00b0345078600581e0844b002c1124233801608ca139c00b04e506de00581b6835b002c0d6405980160162246c00b0981086600582188917002c31c401f8016007a240c00b0f7d11ee00587c88517002c14544598016130a229c00b0d190bbe00582ee8503002c140445180161f72188c00b062106fe00581be889f002c2bf444b80161ff2221c00b100910fe00584a48863002c285442d80161c02214c00b0db9058e0058162818b002c062417b801605ea207c00b087d0df6005837c827b002c09e440b80161802102c00b0409100e0058662822b002c08a4401801613121ffc00b09410e0e005838284fb002c13e43fd80161cc21fbc00b0c6d0086005802087e7002c37e43f1801626a21efc00b0c7500ae005802a8173002c05c41a78016069a1eec00b25b10f6e005861685ab002c16a41c78016071a065c00b019509de005827686ef002c1bb43d3801620e21e7c00b126d0af600582bc878f002c34a43bb80164a821dbc00b18d90eae0058f76873f002c8d2439b8016327a1cbc00b11e10e4e00591aa8723002c703438f801617321c2c00b20810e06005858a86e7002c6f0436f801631da1b6c00b1d250da60058d6e86cb002c7b2435f80163e321a8c00b1d950d360058f128693002c7474345801635c21a0c00b1f250cf60058f1a8673002c69c433580163e62196c00b1f450c860058d76863f002c7224317801638e218ac00b19d50c4e0058d628617002c6d44309801632a2183c00b19550c160058cc08603002c6e842ff8016372a17ec00b18950bee0058cbc85f3002c62642f780163bfa17ac00b1f1d0bce0058d3485e3002c78b42e380163da2170c00b1cf10b7e0058e0485af002c78a42d380163a42164c00b1c750b160058d328583002c6ae42ad80163a1a154c00b19f90a9e0058d168533002c6b9429580163562149c00b06250a360058ecc850f002c6b0428580163b3a141c00b1dad09c60058ea684d3002c683424d8016336a11fc00b1e0908d60058d26845b002c6b2422b80163e52111c00b1d3508860058f70843b002c69d421b80163e92109c00b1af108460058f828407084c00041f588620cac18f8bc683df002c92486fc83db42bc28c80150da907a60f481ed1a3d07a610782151a09074630e8000838b0b4c15640af842a02ba0ddcd69041e357a0dcc00b1f1e3ba41058e5882670ff409941b180161b7a0cec00b083e358a0c9d147068d063e143829b08f637b2013c00b004d061e00d808482fb) (ReplayFast.packedGroup 6 0x4c1406c40c585aa00ac10e80af017a145c10940b984d65004a0b826b0142492c35c86ad05aa0dcc111832d07e6036411d808b08fe02cc10940a1890a121c1b980d881031d743c6404587360cf4342833480330064360808100321b0413b8087014202e420e8045018e0bf417c812704d102e605080190d821ad40009357018e02d2050c0190d821ad400086a90cd60a9c17882e1067a02849ab8271045e10aa050c6c108360282041c2a701fa0bc2038c28507920d42022c0190d6a0824000401980e2068c062803f010e020c0bf80b90c9e01148e384f30032211a05cc089034502d6153820904d1020e038808183e20102038c265034621340f940578cd60174a0080830346015c35586b7000209940a081f3008a193c95f84f3077e192405a87ff00e2020405f8320816b0b14169834105ea13c42c9884304f61b4414691fd157e0d1202bc2d500ae0872041d40105aa017433586c10d721ab4245821d04460004196804d0b7a164c13281f3010613c413d884305061b4490182b50566084485d83f681070efc1b981410c9d020605f82c10532164c0c8803f189e0a1a038c2a906720b142b7824c80bb500435e82d5043a1af416a86bf00af0324115405580aa1a2c338833c80ab0b5c33983408083015402082650112015c41a80a080af02e4020805d04ca007c042800f00aa014c02b9127080610d435d818d0275010605c800f00aa0174132801f010209dc8938403006610d435d81c901061404038858f016a04840a48041037d02d608182550225020e35d8277255605e2040c0b900ba099400f804b001e0154040843525ca02d42b580cd008e1aec23f804501b201ac1a482a7037a0bca040c0b900ba099400f8081010620d4153408380aa099405c805d003e020406686bb0096031c18482f1010603648a280fc810715642809181224a020a083c5a12059032e0088087027102e605c805500ba032a066c0cd082d032e132822704ee440428b803b02f60c4c0638b0304e6011c0889401020e26b205cc055090e0d1c04d809904ca02240f680a104aa095c0838ad881430a9c1a680c905ae121435d80d907920bc203dc1c113f1015603d805500ba000405090a50172070c0b781cd2846032a0e6d1cd0001070e02e800100f6028485280b900aa07e413080cb23b9070630d8a028197426c1328331054d02e605c816f03f226bc30d81d1134d02e656d8add0c36074456940a180f602840838ad902de26b2050c07b00aa017400080b902e207e413080a08173015402e8001014e097c050c0a10172171c37481c280f7015402e8001001e01ec2818d47224610d49e180a1061e1c443ef827c80f70d54053405584ca063403d800f00ba01540e084350886032a0e0c07b0036449c040c0ff010e0b64029843e80f700cc03d808103da0d1c84d822682f307040bc41c985e2030414c41c183a60704170417985c608fc0de82ac80ab01540bc808080ab00cc00d87170e220154038858f0fbe003c0df8149057a40b49e141bf805a168404582650625015638787110e2e006c00780331c46015494991510daa490c9e1878d073a0fc47e6835b285902e60df92610171070e136827681430984132827705e219b405091ef0679028634282a703860b8202ec05d04ca028413b40fd87920d32050c26523b603f4857808100ae028409d817987c60f9403d803303da42141a340a180f600cc0f680a0827704ec0e4836c81fb003c02e912705da476c21a8443045a032c061864b05ad032e0e682de80bb0c3413291db00ba146406593d9008d0176186826505da476c007805d00a6110c18481fb084205e40ba80a701fa0bc400591ef039103f62d292930a0247c42c1801b01fa0b62221c25f04c20d52210c1fb05ad05e6007818702f10176065804700ba351c91e41fb85be014c0fd81cd839a0bc2186c2ed0c321dc4210851900a6003c21a814f11fe1dac22188d515b22b5c042853315d2495c5698833101221dc1868adc8887108428c800f086a03fc029808702ea236416c843f8b42237a21ac7f523f11086210841f086902860508798886b0bb4317442184ca0bb4a11841785ae032415340cd819a031c16242ed882e1adc21080cd01920bb415341cd839a08fa176c0530a3200cc1764421882e021c35b86b505ae031c16280330a32014c00d80850139105e35b86b50807100c06680c10689100e16b80c304590eb616b82f107860d321cdc6730cda0bc21a4c2a906920f241b64361869a1414794433b86c20cec20041a387d6068c06c4247848e1fe42ff437b94060c8c4f4436f89f215a209cc7e302710c760b28a7a85170f2406c42678a06506c271405f825e017c0ad4253811e05da039c07301b1045e08b823e80bf04bc2a384f5005a021c02f4217876203620fec54701da13dc8a4844a8327513406c41858c3a0c720c0c4f901b105e60bc818117bd02262118141109a0c4c0fe80890836009409a86670d8e1c44364414183fa00fc0c2852f0a5a14a428e848704ca094c0a081930b1d06160bf818503fa14bc29685230a52072c14540758a4601d20ffc84d062507f64268423004a10840fe84ad005907f6211802503fa16cc36c86f083fb108c20b841b007e108474481fd09a2127424b81ff08b210fc0c1808b004a0994011914100e6470a0ffc49701c6)))) (q (q (q (ReplayFast.packedGroup 6 0x9a0bec2cd04cd05ee806823282f3148c3e941778eee1e0209dd0cb0001032e28a813a80130024065417383d2000a099c549026505b63e08304824b1dcc0924167877e0e8206cc3ef01b1058e1f380d882bf0fa406c415d88ee03620abc47f01b105461ca80d8829b17dc06c414b8be603620a4c5e701b105062f780d882730f8406c4123876a0362090c3b301b1045e27f80d8800b1bdc00241138ef216da013c0c5014e2a340a5855b004e2ac454683270329031600780c4817f02fc6a741018bf2036207ec48901b1039624180d881c7078400040df82fa037c6c4829b05fd037e0be8dc0805300a41b3840081a71d8c00082f104120a12054d24309a2038c0548fa7088a03640698257040e1a0c18240d38a52149c6568caf078610e2068c173000502be00e80ae819b342c1e183cb1a1103267748ee3078a343200cc3eb01b2032406680191a3503361e183cb1a3103261f580d91e5a34741e28f26818f0f3c1c983c3075a3e0470440c583f2093c0b28a8c812f050404b819680ff000c0dc83eb01b2342c105807e817f3eec1e48fae80bb017400140bd9f8e354c1e48fb281733ba47db820f05e9015e001805701720f1472a820b1dc502e63e3800280af137c00140478006011c2168057078a083c77140b78636000a05ac167045502860db83aa812711f406c40919662150459b408392b22fdc5f88b8717ce307c58d4071a46205a408040598a02036200ec253003a016416a81770d862fea02cc17700b203642f9877100e20afc849808280e307540b58071056205dc15b805901b213fc16a8771048a0cac1cc80ff0b460ebc11b8265031a18b2041c171059501662378093057e05ac038855905aa0de427583bf010607540bb877102e20b2c28188ff224e092c85c85d1013e0d8c0489137046e0694035890d01d6039c3a887f3085e0164322849b0e6a063414940598332449c07580e71f9a1d4402c93c9031a3392048d0b906c6449c28182bf02ee1dc4050913b22861b5c3868fcd02be4da4048816281431b8c85c832f224e027c2e880ff0ab20efc0ea8237049201ac0cc82d1040608f40fb8281014242a49e391248143174428183bf19fe138c04283a90c8a073c1e6881f11cd024e0b580710ab2020c0bb87710dfe042c02f81710596140c60b909322760572038c28900e1020e2ae877d0f062602038c2af151d01b618986070c1215ec2b980b7076e14c202ecd0b041e35247d640579aa20f147d8404787960f0c6a0820f1a1101161b58151148d00a6014834f067d00a63ec8739067d009614f8d0280333c941e48f2c8007000c1358003004a00a493081a304ca07640d7801900ae122411a836505160b8a012c02900060094022819f07ae068a022c0470089013e0648428808f000c4698024808b000c012802903461ab4a0c80290346000c05c80251fa20004214840f006e206418b820d06a100960018029008e068c022925304d645d4a0b8025014206ca023c00300ba09aa022c045009e09ac0014045808a00a400180010852123410680470506505c000820d000600a421480470506068c35e826a808f1dc416a804702720dbc06c4047800219bc16a877100da0364244848301fa011a036c06900e21afc0704045808a020c001826b0d7a01b41f9408380520c5c02283150006068c207844d079203641358489089d01160148315009e0114a0c81a2808b032402282c880db500416a404f8052000c35c86b3034500660d781d903ce00640274029800600a40a0826a80532134014404f80ae0862014c03f2202313c0148429008f02ec1e340298006108c014862f0d721acc4654029874e11242118003076a0ec41e8862f0d6e048c8db82d5042608ac05f821c8007000c02384230c5e033400180470892108c014404d87da0362023c0cd0006107c02281130106036401494190005011620f86b10c5d00a635a84890189000e13b804f0006011c026802903ba01b4041834d00020bc42c982a7019a145c6958405067a01145b285bb02ad01b6066816d04ed013e0018047009a00a40ee80cd022605b420d8189012602f4090404d8612031c112404780060c1c409884d022500a60018001008e02d413b80c710260b8413880030a2e1014066816d010600a406c814d045e120c19e834b0055011e001808b009e4d5a014c11308a1000e0bd80c70626011c00181af160609da001c459072e0c4c023806d061605ec16f8029009a1eec3d481bd01a20bdc06980690005034616182770c9a4fac2af406d81160342001c2df00520c2c02687bb0f5206f400082df0b3a00a41ef811700da000c06f404d80020b7c2ce81bd0315011e0668313031205e406c808302f60b84023808b072e116402680d18292049a026c0d900d20b7c18581910616013416f80290626000492a87b70f761b443d480e501a6037c1bb82f701a2169c36d8437067a16fc90681a104720ac4420839082f305ec170804d008e000416f80290626022c1df8179013a00ec18581bd24aa1ef43cd918a837b0b7c0c8c2a107bd05e6189808b046504ee28f833282730d441e2828c8227096c122825702262c7a090c00102f608249ab82688227500416a81a3018e0bf417c821d0d6a00040bd8209007a09a40318c4e8223121406c40fda49644042a1800f007607e4219806923ee) (ReplayFast.packedGroup 6 0xc8c014403d8ee240e400e402980e2003c0aa4013802609ac35c84870d82007403b801304d6121c00e808902221afc36086b909a63af400180bd041e00a401e80450792334c031404598ae018a01eccd500c500a677381451a25004e014803d02fe004a01ec03d00530674045817a80271a4c8c68013000610c40b9841b00ea0d84022806b065202dc0138043026a02041078c8b21321ccc01484790cca2cbc7594081802605cc20d800300ea0d840358027086232e484c8733005211e43328b2f1e7501d620d825b040e0854013806b1dc9011620d801302e610c4001836100d6011403a8553001e039484c8069026a0dea03ac099082610c4001801d00421e342ab9099039604d4097828f066d01ae2438111003a0f2401086bb01a5011620d8361002605cc0018045001e0394034806b07920dec4d1818f01a50116013801d00421e3404087330ebe010c2008323024a2c847598eb1047219b473781dd01a500a600e878d0041004e20f809902f6490c022814d0026044407281390f1a1bec1ba40138136107c00f809902f60624009806f0319004e04d841f003e0624009804502b2026436a817b2486053420d854901e600b409a8075008600a419d8707208e05540bc84b5035a0c8c2b083ff035103ce04c817b0836465c04d8c4701e5062604286e082b3026c16c93c900a606640738158808b02640bd8db3008a10ec9e44045883e026400f809b0daa011424384790311011604c9179083e007403880210d52009c3c6825b0c3a07443b081bb097a011420041998a920e7c972417b82f606720cbcc43064e2ff2033c11700cd064622086e083134df4332400b8312002c348867f066905560d5815482af055c01340c981920bba0aac78f140503360aa804281930334064418980160bd433c83408297052c0ab80a682bb11c40af41598dc2057202ac055000105463a88444806b00d437040b9a112010a02ed0330085011e023805d017101fe0198c7d0dc1015e03f805705dd053e0a7832906562d4a0a7cbed064a2da20a6c1c50d8a009a0a4c46508de2f7a092c32f05ce0f74021410d829a009a07ec6af090e02ba074c54303021592070c3710d8e009a06cc14b004d019e0a480d8808703840b780e1032e429427d80e101d22b3c033819116f21bfc0878043021a024c013827504c20c7408690fd021605641368c4880874df45dc8043175a03a45678baf024a03f401382611a022eda092c043280209e2021c19f0086121c01384fb03424c445d740e981c2066409280e1032e009c0cc80e901c24df427d8189176e2eb45dc92fb0c3a1dcc0d08baf03c611e4080821702c621e41c481510dc62ec4274814e83432edc9be8bb90ee61874493825b18d6153419780a501aa29ea0ccc19101c205bc5bc4125973e065a074c0e102de0644070810f124e2de437f81990ba617d40138bb7033e010c2a1937d09f62ee40928baf02ca429453d812f021643f40748159093a0eea0cccbb7033214f407081a103222de437f8927173e4df427d87fb004e4bec38f87710c361b8c3a1887f104a239c5d880e9063906860c88b790dfe101408b87210e3e1dc43718bb70a7a067c0218b9f26fa009c97d846b0c361d0c43a887f087a2034049821702c60e24206419183120644158892714f6067c02180d526fa0d8a0cfc17101c10666070819782e2010a0c8c16501c106260b780e0818b0fe4062414f8a76441a070c0e1029e003c021417d890e009a0a7c14f01c104b6013814b025901662ad801d1fce1b9c06d865300b22bb20a7c55b02ea249c24c9127029e2eb404280530241053e0ba8bb70ab600740ba849911fe2ec42349257106617845a38fe70dce036c3298059205903864f480e1038e27cc4e3814f26fa150c4f4832702fa27ac0e88af882fb27a44fa821f10ea411444c89b2829f03844f4408f811e009a0a3d401004d04861238002823f01e418740e182ea010e5d9892b023e0484568814f16f62d2c16786fb008627bc281814705f6062432f80e114fa449c85c80ff206e0c3c323870d02fa01e405583bc83130484568804313de24ac0fe414f829e038453e414fa15a047a090cbb302422ecc12e81af023e038453e9127058e48b45bd8b110332023c13682e11766051c5a5412d82ae085c0b1411f9766047c090c16f13dd047e5e48bb301c229f485c88ff065e2f0c5a5903701b605dc5e340e182d22eca06cc12102c5010e0b78bb2804f009c02182e8814f045c10b80d88093440c3c4404381c205bc013c12d176a009c0ca8189003a029c0248c010e5a2ffc14b804317e6047c272905707fa11a42a48be0809301245f980438312029c01388ff008501260c4801d032a04b45da8027029e01243b582c713c62ffc0d3827f07b5012602481898312009c219803b001e150c4a5812d0132090c36a800300a61b840c5c0e515f106260968bb50c5e47341ae8bfe825b009c81989e3004e06245be8c010dee40e4600894b004e0074053817103f242e447f832f17e62ffc29d84e50e4e220c234845d17c204b45f541899296009c0a787710ed607e40b880a701aa2c341978b1f180213ec8528bff225a222444587ab102a06245f0931101ca0ae45f541898dee009c21980db1296035419788b717d6024c03484ef221e0652062c2170889009e06280a702d6)) (q (ReplayFast.packedGroup 6 0x5c0d181e503be025c0138023004a026420280730186007c1148020804f088c072803680470e0c072840e80430d7c1a880e5041a000200fc17d003a004c14a831f0166034c16e400d801607441328013012e007c0f2800d00e6006c0058013012e026c04480990046163c1c780d7037a06fc033813d024a16b41c3400d8026002c0e8817d003a025c132801f03ca009400c800d0041009604a80e506f900862a4808902fa11bc22d81cf00ea05ec066401f8032002c0e8817d003a0224132801700260bbc02b80c9008e076405e80e5017e0094770846f045e362a00cc00b03a205f400e808904ca005c00980210032025c00f805701920bbc0ec8047017a039405f80251dc211bc1178b348043002c0e88089002e004c0d1801f8016099403781868033002c0e88230801700840058089002e004c00f801904620eb200cc0190132403401580198026002c0448017003e00640138313002e004c08b816309ba0dd2013c00b0112005c009801f0032380400580f50102006c00f8549004202240be80170026101405783b707260f3c05b8419004e0c8c03a806702f1009e1a6804105be0cf40d78030803f002c0be801304ae009c0bf8183003e251405783cf016e11bc22e82dd1271009e010800b0112005c00980270462068a013c257001605f4013802e805b05ac0b8898a804f009c12b8245106a01e40b889b4804f010c2378099005a009c06080130042002c11883448087095c005817d005f091458e402780a602c4013809b0dc100b612b8245001605f458e85490016022400983f903a6068424d809b008604e42aa809902fa0074237802d02b2049c05b80b4805b014c0c44021801605f4010802d04ae2fec22e846f00862fb2016c00b02fa00b4017826f17f5010e00985490016022409c817d003a0b7410b8f09008500be009800b011200842a4817d003a11bc01783f905ba085c7868139008702dc205402f804211740ba8bec805b004c0058089002e006400d8029004f00b489340218016022400b80130052009c00c8021224e006c016c05301090086009800b02fa00a40138549025e02242ac8caf0e76007479982d7002e006404c802d0042049c05083cf0102219c05b806102fe476c0ed81c880430c6c01081ce804f091412b8b20804305c4501400b84b6008423880130016009c05040218026005c00580e11fa2002c0ff8013002e002c071825b005e028422f8021042e053a017c00b0057004c013c0171fa20382005d2530026096c00b8423003200cc21281ad0352002c22980c7076e08141e7839309020084091821701fa1d74046805110cd008600b8013022e058a005c01304b6005c21180190066106421281a7035a06a40db81b90b62032c054873b0016010c0978044802f008413281eb0242005a010c0270042005c009939504b6004c00e802b1e6611cc0e74027809e0084013854900aa00bc238818a805f070412d8013005d015601380210382013c12d801300aa00be1e78d67248602ec01740558042005c2398471039e0404020404f804201b401381c1035a0154027406d8aa6155c03540558026131c268831102da3e9c0ae404f804e00842d281cd035a04fc2a48017002606640998131025e013c85f83b90eb5013e0588053008a000a013c021002e004c04c8319036606fc02a4021802e004c2a4804f004201dc044842707f6204c0e34021809e0084027817d003a004c04480270132067492180d1021a476a010c17d003a004c0458fd10041013e0be801d00fa03cc93081c2802f01b402780c500ee1c4400b40c582fa204c057406d809e05f400e801300fa03cc930809707e5013e08a847108be004c02781c100da03147e88054818b004c09a8c71018a053a09ac01305ba053a036c04f08e2117c00982651fa207ac16e814f0005013e036831904ca079c0f5804e80db11c422f84730026109422382dd00da09940f5818b00060336618832917d101b62d281ad035204d40cf8419084a108c238801300ea026c06681b100da3a2406581c5248613440af41158026096c0e88cb1195e04541e780a102fe16ac0d381a90085045608a81c18b4a070208ac01303a2204c08a404d8246013202dc66b00b503f633585c8804f03f401341e38cd64f6a0f0c66b08e907763358278815319ac054414b8296009a0eac66b091d074e32b802682430b9409041d18cd609aa04bc097004d073e17281f4839b19ac1e041cb85ca0d0a021c241008507261558042838f0b9415d40898112009a0e2c3030085005e00b802683870b940f741c18cd61eba0dfc2e5048d06f623d802681bb037402141bb8fa2009a09ec13d008506e63358460836f19ac3d341b18362010a0d9c2e50ccd04fe335813e835b19ac2bc41ab961a010a0d4c66b2839069e3358c98834b19ac12f41a18e96009a0cfc66b20bd06761728410833319ac86e418f8cd6510a0c6d3ed008505ee0138661008505e6315804282b34204013414d8cd610520a2c66b0c5d04e67ef8026826b163402141258702010a088c66b0cc903d6312802681e71af401340e58d6e009a069c6ab004d02f63528026816f1a84013408b8d92009a040c627004d01f6359802680ef1abc0134075826a010a035c66b0f19018e1ac8042802b047410d400d802a0034370405b804e01f402d80f4808b) (ReplayFast.packedGroup 6 0x2863408002813714e40014099801647ac0014097834a000a04ac0030016473a048cb190005023e34b8002811b2cbc001408b831e000a044d3df0005021698e8002810705340014081801621a203fc00b028a000a03ec975000501de861800280e704fc001406fa2fa000a036d167000501ae00590f280cf11b40014063a0a6000a030c1110005017e12d800280b3098c00140578c7a000a02ac61f0005014e30e800280a3186c001404f80162f92024c00b17b5011e0058b50808b002c4ac404380162a12020c00b170500e60058bde806f002c49a403188c6000a017c4670005009e2358002804b11cc00140238d32000a010c7730005007e0058be28033002c4fc40138016285a008c251000500260358002800f002c58b40058016000c0a281848007000c0b8800b000a051c5ef8bfb0c46004400386e30006043c010819506564af4000887f0b5a18c440686090c0a22845f4801f00110046002814700322fea003c1950016000c0028147000e00445f88bdf17f6008487c86e7206a21ec95e4011a4ee002c0ca8547092e00140a3800717be2fec001816515161564097800b0c460cac3b280008013055c0da400782e2000a002c16f000700240018013215e006c0088007000a000c02986d48027000c0028259002e40da001c013000a000c89388ff0a06092c5768d47013e036c00b81750016008c3a78013028e008407d8083026e495c91993f317d9005e07f91590091000e00181948013009400b811f0016065400d8005000600cc004809c802f065400d8005020a03fc001803305b2001407f810b032a008c0098021004e0cbc0ba800b13f2280c4ed87270c460cac376912c8007005c001832b1405009e00d8160804b001400d80250ef6449a012c01302ea002c0ca801309d611bc0a380230e9e0014010802713f2280c2a588311066411408d89fd004a1b8c5ce91350a56276c197912c804b002c50189f9004243ea011c0250046023c5024025804600940478c02804b06540058021000a23fc011808f17ee004c5f2846924ae20ec3d288330bc2449c04f80590dce01943298b23019e01e41248ade804705d4009c1470046004c0478a2c8027002c0a3802314260084515872713fe004c4f082eb110e21dc3eb4013800a04bc9ee800b028e008c0128a23145600140478a2d0e4e042c37f8a1311461564010832f00c626f40e58455143600bc10b81170296004c0ab84e3007212742928150805f00841008194804b008c0a3800502161bfc451805e804700140a3808f0a06006c0118bfb17fa1c9c816800b028e2f7c85c832f224e008407580e70ea22fa422a8b1c8047002c00281950036140c047814721720cbc47f91270042008c012802f1872256457781430e4e191c81685a101b602ac0488455185900be0028023004a065400d8503028e42e41979127224640b406d80eb01ce05dc3a8800d05462bcc618810900f10096005801b0a06023c893809f11fe03fc0a38c2718762bd4323830f205a16840328079015610bc6194023800a0654281808f028e42e419788ff01fe00840d7825d05b6008c0cb8c4318760dfc3f788771262018c1d78f490559008e00281950036051c85c832f11fe449c0108023004a00bc1518ba1209e063440180e70e5a1d4422a8c30805f051c47f90b9065e065401282db04ba449c04f812f00420c9c1bf87ed0fde203c8228877218e1d2437984bf17364c0c8278803185a039c31f4025801630944ac8b9521da05da011c005032a23fc0a38023001a00140ca801b0a06051c47f91270042008c15183d51862440c055810680470fd44148b30800b0654012800502ea008a015c2a50601008e012800500461b8c93e8169028e2a943738aac8047002c00d8025000a051c047802b005e2ab454c8aaf0a7a408c43f88250016051c0478aaf155a1c9c54c800500422d9c5268455153e012c01188e7154900be0128169000900ae0478147000a05a40058aad15322abc0eb8a72800b002c0a380210056251c5ef8943151615440478bfb17fa14f4393802f08ae2e2489686f7110e2224445888d0bc221dc40a803117e2124c0208195100e1b9c3a480370c42239c204838d080e004c2898be9025604a405292cd234212dc253800505221252020c00b028e00840478bfd17f644b4443887700622fc42f08bdf0a7a0e240ca80378dce1d24254829d052203e2018c00b028e2514025402f8016051c0158503128a040c01791df24fa151c07685e5204a03bc0ca850703760e8c07d80790bfa037a017c14700562a2c005814717e2023c5fe8bfb0e4e00840178887163a4d640188be90046200c0b340318016221c4008147011e2ff45fd872717be00841ab9359218e2fa425c84bf002605241c58bdd079900be005814717f606543738bdf004221dc95e40238a06055c011402b801605ac5428a8f011e2a44017802b106500be0058a8508d222ec010925700962a22015c87700421c9c311823126a5009e00585370a6a2f8a012c1471329008e08182170aaa036400980a70dfe21e434383a48043051c00e401f801601fa00cc2310005005e19280028027045c096400d984a002e0058265002e004c0e8817d0112007400c800d0346079404b80250136008c00f86e10786014c0618368803f002c0e8817d003a003413280130112))) (q (q (ReplayFast.packedGroup 5 0x1c9c02b8011004600dc42b86f7208a276c031805d13150066003800d00621d3c0058018801b003400fc007002a1d3c00f800f140626d4001807d13f5007e3a7801d0012007a006c74f001a0024015844d006a00840819093182e1bfc0a085110325008601a801d006600845fd4033800e14d40198b21171a05ac37b8353151e029447f84e517e900ce003853500a21c9c0198b090072221c4468877106e1d0c92b86e324fa2c6a01cc6f720f2431c3da8a46806f001c03b908f011100ce0198006806b001c00a8a03136a27fc019c05700220284057885709724114044402b800e1d3c0068009003a085c08b80150056029c0b18073004e3efc019807900f500ae00381010ba61d3c00e8009005600bc019c265106a3cca015c007003a00544ff8b1d17f6025c02b8727011e215c82280630eae1ed45454019803a01fc04a80091f7d00563a78019002a0034048806100fe025402f802581623cea00ac01500320094219852b0a861564087806900563ff426a84e1006601fc058819b02e500ae219803b010e0272012c019002a150c57c812f099e15840ad80070e9e00642a18af9002a021c015808b086600f4087915523b2060405b8069015a00d46aa8d4500ae0e2c58d4019800e005400c802500ba02a40b88b1c804b006401e81710043001c5c48b1d0022478402b8082803f001c013874f016a02440308fc0803305c45fd401582ca2a3c0298a548027014c5ab400d812603a2003c007003e001c00981750019004e003800f02de004a003c005002a003c2a18019004a013c010803900862be4226803700ba43f4003809f010e0044036802b11161e8442e80cf00de019403485d30302024c02680b2806f00542a180250072010c57c843301b600dc06a832f009e00840078019008203dc896888911161eac42e8045008e024c04d8048808f13bc08c4045802a003c0514039802a003c0b28018804b4df400ac01d007200940238015001201ac0218045017901ae0b58038808b02e447f9057008900560238039004a007404286e30dce005438d804501e249dc03583d907a5021601c8085006e1394276804500960062042c0470072009400e91e3106621dc04240bd82e20062040c6e700a200bc92b9279106500ce019819080a701fc029832b000100fe0409368805700fc04e4015823a005401582208107423c03b40738b5e020c03981b480b703fc08f400380b6000a05dc1e30005002e00581e1000502de001800b03b90276005809c816b000c00581d481630744001407b801601ec00140a38016028a025c00b009502be0a980028157161c00140a98b2a000a052c1130005) (ReplayFast.packedGroup 3 0x342ad801d000600540048c03164601440088f3f02e21f9c132805b1409005603a80dd000e156c00e816b00e200540408a54801b001c29a855b003a019c419802f00ea05ac0058171001a3efc055800901ba0056016838515110036003800300a2026403d80b91805000e00a800d0006006c02540038032003c3a7803d0006002400f8bfb00422e2484a888710ee24c45ab4021800e003c5fd80512876305c5ab803f0275007e0038027007a000c0b59257106241140368007001e009c00f8021148e005c8274019800e000c58d80a917e9003650180531391000e003800d006200543a78019001e280c4da800300f6)) (q (ReplayFast.packedGroup 2 0x160028154802b0014046400780aa001a009c00513ad000e0b7800280230c940014009800a00a40068093022e0024001800502ea09ba006c003000e009c02c807f00aa02c47974005800a000a004c0172059000e001807f012a06fc00040038012000c006937d16ba014c601400d80262fea004c07f000e) (q (ReplayFast.packedGroup 1 0x440004005800e01fc000801100124f0c004800f0009002603f8007000206fc02f80090036005c2a180d5030206ac84880bb002a009200bc0b50019) (ReplayFast.packedGroup 0 0x1400780010006004a002c00500160032000c00700fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27532 : (runProg 6 (evenMask 217) (s27532,get4 s27532 0) p27532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h78 h87 h90 h92 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1093 u86 86),(R Z5017 u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1931 109),(R Z5785 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z7423,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3879,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1304 u90 90),Z5267,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2083,Z6346,Z2083,Z2083⟩,⟨Z2851,Z7513,Z2851,Z2851⟩⟩,⟨⟨(R u107 Z547 107),(R Z4442 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1503,(R (R Z5516 u87 87) u90 90),Z1503,Z1503⟩,⟨(R u107 Z2277 107),Z6801,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3037 107),Z7639,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4730 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5663 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z7191,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3279,Z7774,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1152,Z5041,Z1152,Z1152⟩,⟨(R u70 Z1987 70),Z5827,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2751,Z7441,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z307 8),Z4096,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1321,(R Z5296 u126 126),Z1321,Z1321⟩,⟨Z2175,Z6438,Z2175,Z2175⟩,⟨Z2868,Z7560,Z2868,Z2868⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4496,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1526,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1526,Z1526⟩,⟨(R u109 Z2320 109),Z6828,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7663,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z960,Z4940,Z960,Z960⟩,⟨Z1779,(R Z5700 u126 126),Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z7224,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3395,Z7793,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R (R Z5222 u87 87) u90 90),Z1201,Z1201⟩,⟨Z2041,Z5865,Z2041,Z2041⟩,⟨Z2801,Z7458,Z2801,Z2801⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4232,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1385,(R (R Z5338 u87 87) u126 126),Z1385,Z1385⟩,⟨(R u43 Z2223 43),Z6578,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2886,(R Z7588 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4568 u96 96),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1581,(R Z5593 u90 90),Z1581,Z1581⟩,⟨(R u109 Z2357 109),Z6865,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3176,Z7686,Z3176,Z3176⟩⟩,⟨⟨Z998,(R (R Z4977 u87 87) u126 126),Z998,Z998⟩,⟨Z1840,Z5733,Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R Z7251 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,Z7841,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1220 8),(R Z5243 u90 90),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2060,Z6174,Z2060,Z2060⟩,⟨(R Z2835 u87 87),Z7479,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z483,(R (R Z4384 u87 87) u96 96),Z483,Z483⟩,⟨Z1430,Z5382,Z1430,Z1430⟩,⟨(R u107 Z2240 107),Z6760,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z7612,Z2942,Z2942⟩⟩,⟨⟨(R Z775 u80 80),Z4652,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5623 u90 90) u126 126),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2478,Z7098,Z2478,Z2478⟩,⟨Z3246,Z7732,Z3246,Z3246⟩⟩,⟨⟨Z1022,Z4997,Z1022,Z1022⟩,⟨Z1881,(R Z5764 u96 96),Z1881,Z1881⟩,⟨(R Z2654 u60 60),Z7402,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1099 22),Z5024,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1955,Z5792,Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z7427,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3883,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1309,(R Z5271 u96 96),Z1309,Z1309⟩,⟨Z2092,Z6402,Z2092,Z2092⟩,⟨Z2855,(R Z7526 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u107 Z556 107),(R Z4450 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1507,(R (R Z5522 u87 87) u96 96),Z1507,Z1507⟩,⟨(R u45 Z2301 45),Z6811,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3045 107),(R Z7647 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u22 Z894 22),Z4926,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1731,(R Z5667 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z7196,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3296 124),Z7778,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,Z5047,Z1158,Z1158⟩,⟨Z1996,(R Z5833 u126 126),Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R Z7445 u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z320,Z4108,Z320,Z320⟩,⟨Z1325,Z5302,Z1325,Z1325⟩,⟨Z2180,Z6458,Z2180,Z2180⟩,⟨Z2874,Z7570,Z2874,Z2874⟩⟩,⟨⟨(R u45 Z631 45),(R Z4516 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u22 Z1534 22),(R Z5560 u87 87),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2324 109),(R Z6842 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3115 45),Z7669,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z985 u87 87),Z4945,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1784,(R Z5707 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z7229,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,Z7804,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1207 8),(R Z5226 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2047,Z5982,Z2047,Z2047⟩,⟨Z2808,Z7463,Z2808,Z2808⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4246 u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1410 u92 92),(R Z5353 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),Z6597,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2890,Z7597,Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4572 u96 96),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1585,(R Z5602 u90 90),Z1585,Z1585⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6870,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3182,(R Z7691 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z1002,(R (R Z4981 u90 90) u96 96),Z1002,Z1002⟩,⟨Z1853,Z5746,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z7257,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3528,Z7847,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3843,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5248 u96 96),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2064 8),Z6232,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2839 u87 87),Z7484,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4402 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1487,Z5393,Z1487,Z1487⟩,⟨(R u43 Z2246 43),Z6781,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2970 u60 60),Z7618,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4672,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z5636 u90 90) u126 126),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R Z2486 u80 80),Z7114,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3260,(R Z7736 u92 92),Z3260,Z3260⟩⟩,⟨⟨Z1031,(R Z5002 u96 96),Z1031,Z1031⟩,⟨Z1885,(R Z5769 u96 96),Z1885,Z1885⟩,⟨(R u124 Z2663 124),Z7406,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1106 22),Z5030,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1969 u6 6),(R Z5809 u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2720 113),Z7431,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1313,(R Z5276 u96 96),Z1313,Z1313⟩,⟨(R Z2101 u72 72),Z6414,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2859,Z7533,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4462 u90 90) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1516,(R Z5537 u87 87),Z1516,Z1516⟩,⟨(R u45 Z2311 45),Z6816,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3089 124),Z7652,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z932 u86 86),Z4930,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1755,Z5675,Z1755,Z1755⟩,⟨Z2522,Z7202,Z2522,Z2522⟩,⟨Z3320,Z7783,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1162,Z5053,Z1162,Z1162⟩,⟨Z2020,(R Z5845 u126 126),Z2020,Z2020⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7450 u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4202 u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1360,(R Z5308 u126 126),Z1360,Z1360⟩,⟨Z2203,Z6472,Z2203,Z2203⟩,⟨Z2878,Z7574,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4552,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1573,(R Z5572 u87 87),Z1573,Z1573⟩,⟨(R u109 Z2328 109),Z6849,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3145 109),Z7675,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z990,(R Z4967 u87 87),Z990,Z990⟩,⟨(R u107 Z1815 107),(R Z5711 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z7239,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3464,Z7823,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1211 8),(R Z5234 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2051,Z6006,Z2051,Z2051⟩,⟨Z2815,Z7467,Z2815,Z2815⟩⟩,⟨⟨Z406,(R Z4262 u90 90),Z406,Z406⟩,⟨Z1415,Z5368,Z1415,Z1415⟩,⟨(R u107 Z2232 107),Z6614,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2898 49),Z7601,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4584 u96 96) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1589,(R (R Z5609 u90 90) u96 96),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6874,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3220,(R Z7696 u92 92),Z3220,Z3220⟩⟩,⟨⟨Z1006,(R Z4985 u90 90),Z1006,Z1006⟩,⟨Z1864,(R Z5755 u96 96),Z1864,Z1864⟩,⟨Z2626,Z7264,Z2626,Z2626⟩,Z3540⟩⟩,⟨⟨⟨Z176,Z3866,Z176,Z176⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨(R u8 Z2068 8),Z6304,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2843,Z7492,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4416 u87 87) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1493,Z5408,Z1493,Z1493⟩,⟨(R u107 Z2269 107),Z6787,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7623,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4696,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u16 Z1633 16),(R (R Z5645 u90 90) u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2506 113),Z7139,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3264,(R Z7740 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z1038,Z5008,Z1038,Z1038⟩,⟨Z1889,(R Z5774 u96 96),Z1889,Z1889⟩,⟨(R u124 Z2669 124),Z7414,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 (R Z1116 u6 6) 22),Z5035,(R u22 (R Z1116 u6 6) 22),(R u22 (R Z1116 u6 6) 22)⟩,⟨(R u70 Z1979 70),Z5818,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,Z7435,Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4076,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1317,Z5287,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6426,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2864,Z7537,Z2864,Z2864⟩⟩,⟨⟨Z589,(R Z4474 u96 96),Z589,Z589⟩,⟨Z1520,(R (R Z5544 u87 87) u96 96),Z1520,Z1520⟩,⟨(R u109 Z2315 109),Z6822,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3099 124),Z7656,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z941,(R Z4935 u126 126),Z941,Z941⟩,⟨Z1771,Z5689,Z1771,Z1771⟩,⟨(R u49 Z2526 49),(R Z7217 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,Z7788,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1166,Z5201,Z1166,Z1166⟩,⟨Z2029,(R Z5855 u126 126),Z2029,Z2029⟩,⟨Z2791,Z7454,Z2791,Z2791⟩⟩,⟨⟨(R Z352 u87 87),Z4212,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1369,(R Z5332 u87 87),Z1369,Z1369⟩,⟨(R u43 Z2213 43),Z6480,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,(R Z7578 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z659 109),(R Z4562 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1577,(R (R Z5582 u87 87) u126 126),Z1577,Z1577⟩,⟨(R u45 Z2334 45),Z6853,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3153 u126 126),Z7681,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z994,(R Z4971 u87 87),Z994,Z994⟩,⟨(R u107 Z1828 107),(R Z5716 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,Z7246,Z2574,Z2574⟩,⟨Z3489,Z7834,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1216 22),(R Z5239 u90 90),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2055,Z6112,Z2055,Z2055⟩,⟨Z2821,Z7474,Z2821,Z2821⟩⟩,⟨⟨Z455,Z4294,Z455,Z455⟩,⟨Z1421,(R Z5377 u96 96),Z1421,Z1421⟩,⟨(R u107 Z2236 107),Z6700,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2924 113),Z7606,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z767,Z4626,Z767,Z767⟩,⟨Z1610,(R (R Z5613 u90 90) u96 96),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7073,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3236,Z7703,Z3236,Z3236⟩⟩,⟨⟨Z1016,(R Z4990 u90 90),Z1016,Z1016⟩,⟨Z1875,(R Z5760 u96 96),Z1875,Z1875⟩,⟨(R Z2650 u60 60),Z7292,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3572⟩⟩,⟨⟨⟨Z187,Z3875,Z187,Z187⟩,⟨Z1276,Z5257,Z1276,Z1276⟩,⟨Z2077,Z6328,Z2077,Z2077⟩,⟨Z2847,Z7503,Z2847,Z2847⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4430 u90 90) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1497,Z5414,Z1497,Z1497⟩,⟨(R u107 Z2273 107),Z6794,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7629,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1641 16),(R Z5653 u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2510 113),Z7144,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3272,(R Z7765 u92 92),Z3272,Z3272⟩⟩,⟨⟨(R u22 Z1044 22),(R Z5013 u96 96),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u109 Z1918 109),(R Z5779 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2674 124),Z7419,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1094 u87 87),(R (R Z5019 u96 96) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1939,(R (R Z5788 u96 96) u126 126),Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z7424 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3880,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1305 u90 90),(R Z5268 u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2086,Z6348,Z2086,Z2086⟩,⟨Z2852,Z7520,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z548 107),(R Z4444 u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1504,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1504,Z1504⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6805,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u107 Z3041 107),Z7642,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4921,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5664 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7192 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3280,Z7775,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,Z5042,Z1153,Z1153⟩,⟨(R u70 Z1988 70),Z5828,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u22 Z2754 22),Z7442,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u8 Z308 8),Z4102,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1322,Z5297,Z1322,Z1322⟩,⟨Z2176,Z6442,Z2176,Z2176⟩,⟨Z2869,Z7567,Z2869,Z2869⟩⟩,⟨⟨(R Z615 u92 92),Z4510,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u22 Z1528 22),(R (R Z5550 u87 87) u96 96),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2321 109),Z6833,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7666,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z971,(R Z4942 u96 96),Z971,Z971⟩,⟨Z1780,Z5701,Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z7226,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3397,Z7795,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1203 22),(R Z5223 u87 87),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2043,(R Z5868 u126 126),Z2043,Z2043⟩,⟨Z2804,Z7459,Z2804,Z2804⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4234,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1397,(R Z5339 u87 87),Z1397,Z1397⟩,⟨(R u43 Z2224 43),Z6586,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2887,(R Z7593 u92 92),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z703 78),(R Z4569 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1582,(R Z5594 u90 90),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6866,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3179,Z7687,Z3179,Z3179⟩⟩,⟨⟨Z999,(R Z4978 u87 87),Z999,Z999⟩,⟨Z1849,Z5738,Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z7253 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,Z7842,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1221 8),(R (R Z5245 u90 90) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2061,Z6182,Z2061,Z2061⟩,⟨(R Z2836 u87 87),Z7480,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4388 u87 87),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1437 u60 60),Z5385,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2241 107),Z6762,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z7613,Z2946,Z2946⟩⟩,⟨⟨Z776,Z4656,Z776,Z776⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5626 u90 90),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨Z2482,Z7103,Z2482,Z2482⟩,⟨Z3252,(R Z7733 u92 92),Z3252,Z3252⟩⟩,⟨⟨Z1025,Z4998,Z1025,Z1025⟩,⟨Z1882,(R (R Z5766 u96 96) u126 126),Z1882,Z1882⟩,⟨(R u124 Z2659 124),Z7403,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1100 22),(R Z5027 u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1964,Z5797,Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z7428,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3884,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1310,(R Z5272 u96 96),Z1310,Z1310⟩,⟨(R Z2097 u72 72),Z6404,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2856,(R Z7530 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z557 107),(R Z4452 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1509,(R Z5527 u87 87),Z1509,Z1509⟩,⟨(R u45 Z2307 45),Z6812,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3079 124),(R Z7648 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z907,(R Z4927 u96 96),Z907,Z907⟩,⟨Z1742,(R Z5668 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2519 113),Z7198,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u124 Z3307 124),Z7779,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1159,(R Z5049 u126 126),Z1159,Z1159⟩,⟨Z2006,(R Z5837 u126 126),Z2006,Z2006⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7447 u92 92),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z341,(R Z4116 u126 126),Z341,Z341⟩,⟨Z1326,Z5303,Z1326,Z1326⟩,⟨Z2195,Z6460,Z2195,Z2195⟩,⟨Z2875,Z7571,Z2875,Z2875⟩⟩,⟨⟨(R u45 Z633 45),Z4534,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u22 Z1537 22),(R Z5561 u87 87),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2325 109),(R Z6843 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3117 45),Z7672,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z986,Z4946,Z986,Z986⟩,⟨(R u43 Z1789 43),(R Z5708 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z7234,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3434,Z7814,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1208,(R Z5229 u87 87),Z1208,Z1208⟩,⟨Z2048,Z5994,Z2048,Z2048⟩,⟨Z2809,Z7464,Z2809,Z2809⟩⟩,⟨⟨(R u8 Z372 8),(R Z4248 u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1411 u92 92),Z5358,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),Z6598,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2891,Z7598,Z2891,Z2891⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4574 u96 96),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1586,(R Z5603 u90 90),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6871,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3183,(R Z7693 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z1003,(R Z4982 u90 90),Z1003,Z1003⟩,⟨Z1856,(R Z5748 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z7259,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3536,Z7850,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3847,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),Z5249,(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96)⟩,⟨(R u8 Z2065 8),Z6298,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2840,Z7485,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z496 78),(R Z4404 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1488,Z5399,Z1488,Z1488⟩,⟨(R u43 Z2247 43),Z6784,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2972 u60 60),Z7619,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4674,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u16 Z1628 16),(R Z5638 u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2490 49),Z7117,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3261,(R Z7737 u92 92),Z3261,Z3261⟩⟩,⟨⟨Z1034,Z5004,Z1034,Z1034⟩,⟨Z1886,(R Z5770 u96 96),Z1886,Z1886⟩,⟨(R u124 Z2665 124),Z7411,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1108 22),Z5031,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u70 Z1973 70),Z5810,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2725 113),Z7432,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1314,Z5280,Z1314,Z1314⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6416,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2860,Z7534,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4464 u90 90) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1517,(R Z5541 u87 87),Z1517,Z1517⟩,⟨(R u45 Z2312 45),Z6817,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3090 124),Z7653,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z933 u90 90),Z4931,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1756,Z5676,Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z7203,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3324,Z7784,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3759,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1163,(R Z5056 u126 126),Z1163,Z1163⟩,⟨Z2021,Z5846,Z2021,Z2021⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7451 u92 92),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4204 u90 90),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1362,Z5309,Z1362,Z1362⟩,⟨Z2204,Z6474,Z2204,Z2204⟩,⟨Z2879,Z7575,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4554 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1574,(R Z5577 u87 87),Z1574,Z1574⟩,⟨(R u45 Z2330 45),Z6850,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3147 109),Z7677,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z991,(R Z4968 u87 87),Z991,Z991⟩,⟨(R u107 Z1818 107),(R Z5712 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z7240,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,Z7829,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1212 22),(R Z5235 u90 90),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2052,Z6007,Z2052,Z2052⟩,⟨Z2816,Z7468,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z414 1),Z4266,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1416,(R Z5374 u96 96),Z1416,Z1416⟩,⟨(R u107 Z2233 107),Z6652,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2902 49),Z7602,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z750,(R Z4586 u96 96),Z750,Z750⟩,⟨Z1590,(R (R Z5610 u90 90) u96 96),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6880,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3232,Z7697,Z3232,Z3232⟩⟩,⟨⟨Z1007,(R Z4986 u90 90),Z1007,Z1007⟩,⟨Z1867,(R Z5756 u96 96),Z1867,Z1867⟩,⟨Z2628,Z7269,Z2628,Z2628⟩,Z3543⟩⟩,⟨⟨⟨Z177,Z3868,Z177,Z177⟩,⟨Z1255,Z5253,Z1255,Z1255⟩,⟨(R u8 Z2069 8),Z6306,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2844,Z7499,Z2844,Z2844⟩⟩,⟨⟨(R Z509 u90 90),(R Z4420 u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1494,(R Z5410 u126 126),Z1494,Z1494⟩,⟨(R u107 Z2270 107),Z6788,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,Z7626,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z796 16),(R Z4702 u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1637 16),(R Z5646 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2507 113),Z7140,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3266,(R Z7744 u92 92),Z3266,Z3266⟩⟩,⟨⟨(R Z1039 u92 92),(R Z5010 u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1890,(R Z5775 u96 96),Z1890,Z1890⟩,⟨(R u124 Z2671 124),Z7415,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1149,Z5037,Z1149,Z1149⟩,⟨(R u70 Z1982 70),Z5823,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2748,Z7436,Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4080,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1318,(R Z5290 u126 126),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6430,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2865,Z7538,Z2865,Z2865⟩⟩,⟨⟨Z593,(R Z4476 u96 96),Z593,Z593⟩,⟨(R u22 Z1521 22),(R (R Z5545 u87 87) u96 96),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2316 109),Z6823,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7657,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z957,Z4936,Z957,Z957⟩,⟨Z1772,Z5693,Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z7218,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,Z7790,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3764,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1167,Z5203,Z1167,Z1167⟩,⟨Z2032,Z5856,Z2032,Z2032⟩,⟨Z2795,Z7455,Z2795,Z2795⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4214 u96 96),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1381,(R Z5333 u87 87),Z1381,Z1381⟩,⟨(R u43 Z2214 43),Z6532,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2883,Z7579,Z2883,Z2883⟩⟩,⟨⟨(R u109 Z660 109),(R Z4563 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,(R Z5583 u87 87),Z1578,Z1578⟩,⟨(R u45 Z2335 45),Z6855,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3169,Z7682,Z3169,Z3169⟩⟩,⟨⟨Z995,(R Z4972 u87 87),Z995,Z995⟩,⟨(R u107 Z1830 107),Z5720,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),Z7247,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3493,Z7836,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3828,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5240 u90 90),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2056 8),Z6118,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2827,Z7475,Z2827,Z2827⟩⟩,⟨⟨Z459,(R Z4378 u87 87),Z459,Z459⟩,⟨Z1424,(R Z5378 u96 96),Z1424,Z1424⟩,⟨(R u107 Z2237 107),Z6739,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),Z7608,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4628,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1611,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1611,Z1611⟩,⟨Z2435,Z7078,Z2435,Z2435⟩,⟨Z3237,Z7704,Z3237,Z3237⟩⟩,⟨⟨Z1018,(R Z4992 u96 96),Z1018,Z1018⟩,⟨Z1876,(R Z5761 u96 96),Z1876,Z1876⟩,⟨Z2651,Z7398,Z2651,Z2651⟩,Z3575⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3876,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1278,(R Z5258 u96 96),Z1278,Z1278⟩,⟨Z2078,Z6334,Z2078,Z2078⟩,⟨Z2848,Z7507,Z2848,Z2848⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4432 u90 90) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1499,(R Z5417 u126 126),Z1499,Z1499⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6796 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7630,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4714 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1642 16),Z5658,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2511 113),Z7149,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3273,(R Z7768 u92 92),Z3273,Z3273⟩⟩,⟨⟨Z1068,(R Z5014 u96 96),Z1068,Z1068⟩,⟨(R u109 Z1924 109),(R (R Z5781 u96 96) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,Z7420,Z2677,Z2677⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1096 22),(R Z5020 u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1943,Z5790,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z7425,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1306,(R Z5269 u96 96),Z1306,Z1306⟩,⟨Z2087,Z6350,Z2087,Z2087⟩,⟨Z2853,Z7521,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z551 107),(R Z4446 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1505,(R (R Z5520 u87 87) u90 90),Z1505,Z1505⟩,⟨(R u45 Z2299 45),Z6806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3042 107),(R Z7643 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4924 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5665 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z7193,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3284,Z7776,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z1154,Z5043,Z1154,Z1154⟩,⟨(R u70 Z1989 70),(R Z5830 u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2763,Z7443,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z309 8),Z4104,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1323,Z5298,Z1323,Z1323⟩,⟨Z2177,Z6446,Z2177,Z2177⟩,⟨Z2870,(R Z7568 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4512,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u22 Z1530 22),(R Z5554 u87 87),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u109 Z2322 109),Z6837,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z7667,Z3105,Z3105⟩⟩,⟨⟨(R Z983 u87 87),Z4943,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1781,(R Z5703 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z7227,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3399,Z7796,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5224 u87 87),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2044,(R Z5871 u126 126),Z2044,Z2044⟩,⟨Z2806,Z7460,Z2806,Z2806⟩⟩,⟨⟨(R u8 Z363 8),Z4236,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1403,(R (R Z5342 u90 90) u96 96),Z1403,Z1403⟩,⟨(R u43 Z2225 43),Z6588,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2888,(R Z7595 u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4570 u96 96),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1583,(R (R Z5596 u90 90) u126 126),Z1583,Z1583⟩,⟨(R u109 Z2360 109),Z6868,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3180,(R Z7688 u92 92),Z3180,Z3180⟩⟩,⟨⟨Z1000,(R Z4979 u90 90),Z1000,Z1000⟩,⟨Z1850,Z5743,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z7255 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3506,Z7843,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,⟨(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96),(R Z5246 u90 90),(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96)⟩,⟨(R u8 Z2062 8),Z6212,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2837 u87 87),Z7482,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4392 u87 87),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1466,Z5391,Z1466,Z1466⟩,⟨(R u43 Z2243 43),Z6779,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,Z7614,Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4668 u126 126),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1621 u96 96),(R (R Z5630 u90 90) u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2483 u80 80),Z7109,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3255,(R Z7734 u92 92),Z3255,Z3255⟩⟩,⟨⟨Z1027,(R Z5000 u126 126),Z1027,Z1027⟩,⟨Z1883,(R Z5767 u96 96),Z1883,Z1883⟩,⟨Z2660,Z7404,Z2660,Z2660⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1102 22),Z5028,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1966 u6 6),Z5802,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2718 113),Z7429,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3885,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1311,(R Z5273 u96 96),Z1311,Z1311⟩,⟨(R Z2098 u72 72),Z6406,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2857,Z7531,Z2857,Z2857⟩⟩,⟨⟨(R u107 Z558 107),(R Z4454 u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1513,(R Z5528 u87 87),Z1513,Z1513⟩,⟨(R u45 Z2308 45),Z6813,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3080 124),(R Z7650 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z4928,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1749,(R (R Z5670 u96 96) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2520 113),Z7200,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7781,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,Z5050,Z1160,Z1160⟩,⟨Z2017,Z5838,Z2017,Z2017⟩,⟨(R Z2783 u86 86),(R Z7448 u92 92),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z344,Z4118,Z344,Z344⟩,⟨Z1327,(R Z5305 u126 126),Z1327,Z1327⟩,⟨Z2201,Z6466,Z2201,Z2201⟩,⟨Z2876,Z7572,Z2876,Z2876⟩⟩,⟨⟨(R u45 Z634 45),Z4536,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(R Z5567 u87 87),(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2326 109),(R Z6844 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3121 45),Z7673,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z988 u87 87),Z4947,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1801 43),(R Z5709 u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),Z7237,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,Z7819,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1209 8),(R Z5230 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2049,Z5996,Z2049,Z2049⟩,⟨Z2810,Z7465,Z2810,Z2810⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4250,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1412,Z5359,Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z6599,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2892,Z7599,Z2892,Z2892⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4576 u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1587,(R (R Z5606 u90 90) u126 126),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6872,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3184,(R Z7694 u92 92),Z3184,Z3184⟩⟩,⟨⟨Z1004,(R Z4983 u90 90),Z1004,Z1004⟩,⟨Z1859,(R Z5753 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z7261,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3538⟩⟩,⟨⟨⟨Z165,Z3854,Z165,Z165⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),Z5250,(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2066,Z6300,Z2066,Z2066⟩,⟨Z2841,Z7488,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z498 78),(R Z4408 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1489,Z5402,Z1489,Z1489⟩,⟨(R u43 Z2249 43),Z6785,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2975 124),Z7620,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4676,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1629,(R (R Z5641 u90 90) u126 126),Z1629,Z1629⟩,⟨(R u49 Z2496 49),Z7137,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3262,(R Z7738 u92 92),Z3262,Z3262⟩⟩,⟨⟨(R Z1036 u92 92),Z5005,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1887,(R (R Z5772 u96 96) u126 126),Z1887,Z1887⟩,⟨Z2666,Z7412,Z2666,Z2666⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1110 22),Z5032,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1975,(R Z5816 u126 126),Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z7433,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4068 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1315,Z5284,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6418,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2861,Z7535,Z2861,Z2861⟩⟩,⟨⟨Z579,(R Z4466 u90 90),Z579,Z579⟩,⟨Z1518,(R (R Z5542 u87 87) u96 96),Z1518,Z1518⟩,⟨(R u109 Z2313 109),(R Z6819 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3092 124),Z7654,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z4932,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1768,Z5682,Z1768,Z1768⟩,⟨(R u49 Z2524 49),Z7215,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z7786,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,(R Z5194 u87 87),Z1164,Z1164⟩,⟨Z2022,(R Z5852 u126 126),Z2022,Z2022⟩,⟨Z2787,(R Z7452 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4206,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1365,(R Z5312 u126 126),Z1365,Z1365⟩,⟨Z2206,Z6476,Z2206,Z2206⟩,⟨Z2880,Z7576,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4558 u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1575,(R (R Z5579 u87 87) u126 126),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z6851,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3150 109),Z7678,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z992,(R (R Z4969 u87 87) u96 96),Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z5713 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),Z7242,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,Z7831,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R (R Z5237 u90 90) u96 96),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2053 8),Z6014,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2818,Z7469,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),(R Z4274 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R Z5375 u96 96),Z1418,Z1418⟩,⟨(R u107 Z2234 107),Z6688,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2916,Z7603,Z2916,Z2916⟩⟩,⟨⟨Z761,(R Z4588 u96 96),Z761,Z761⟩,⟨Z1591,(R (R Z5611 u90 90) u96 96),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6882,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3234,Z7701,Z3234,Z3234⟩⟩,⟨⟨Z1008,(R Z4987 u90 90),Z1008,Z1008⟩,⟨Z1870,(R Z5757 u96 96),Z1870,Z1870⟩,⟨Z2647,Z7282,Z2647,Z2647⟩,Z3553⟩⟩,⟨⟨⟨Z181,Z3873,Z181,Z181⟩,⟨Z1267,Z5254,Z1267,Z1267⟩,⟨Z2070,Z6314,Z2070,Z2070⟩,⟨Z2845,Z7501,Z2845,Z2845⟩⟩,⟨⟨Z512,(R Z4422 u90 90),Z512,Z512⟩,⟨Z1495,Z5411,Z1495,Z1495⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6789,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u43 Z3011 43),Z7627,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4704 u126 126),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1638,(R (R Z5648 u90 90) u126 126),Z1638,Z1638⟩,⟨(R u113 Z2508 113),Z7141,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3267,(R Z7758 u92 92),Z3267,Z3267⟩⟩,⟨⟨(R Z1041 u92 92),Z5011,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u45 Z1892 45),(R (R Z5777 u96 96) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2672 124),Z7417,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1150,Z5038,Z1150,Z1150⟩,⟨(R u70 Z1984 70),Z5824,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u22 Z2749 22),Z7438,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R Z4082 u96 96),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1319,Z5291,Z1319,Z1319⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6434,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2866,Z7542,Z2866,Z2866⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4488,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1523,(R (R Z5546 u87 87) u96 96),Z1523,Z1523⟩,⟨(R u109 Z2317 109),Z6824,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7658,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z958,(R Z4938 u87 87),Z958,Z958⟩,⟨Z1774,Z5694,Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z7219,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,Z7791,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3765,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1169,Z5204,Z1169,Z1169⟩,⟨Z2035,(R Z5862 u126 126),Z2035,Z2035⟩,⟨Z2796,Z7456,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z359 8),(R Z4216 u96 96),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1382,(R Z5335 u87 87),Z1382,Z1382⟩,⟨(R u43 Z2216 43),(R Z6534 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2884,Z7584,Z2884,Z2884⟩⟩,⟨⟨(R u109 Z663 109),(R Z4564 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1579,(R (R Z5586 u87 87) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2337 45),Z6857,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3171,Z7683,Z3171,Z3171⟩⟩,⟨⟨Z996,(R Z4974 u87 87),Z996,Z996⟩,⟨Z1833,Z5726,Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z7248 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,Z7837,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1218 8),(R Z5241 u90 90),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2058 8),Z6122,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2830,Z7476,Z2830,Z2830⟩⟩,⟨⟨Z475,(R (R Z4382 u87 87) u96 96),Z475,Z475⟩,⟨Z1425,(R (R Z5380 u96 96) u126 126),Z1425,Z1425⟩,⟨(R u107 Z2238 107),Z6751,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),Z7610,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4630,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1614,(R (R Z5616 u90 90) u96 96),Z1614,Z1614⟩,⟨(R u16 Z2455 16),Z7086,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3239,Z7708,Z3239,Z3239⟩⟩,⟨⟨Z1019,Z4994,Z1019,Z1019⟩,⟨Z1878,(R Z5762 u96 96),Z1878,Z1878⟩,⟨(R Z2652 u60 60),Z7399,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3579⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3877,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1301 u90 90),Z5263,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2080,Z6336,Z2080,Z2080⟩,⟨Z2849,Z7508,Z2849,Z2849⟩⟩,⟨⟨(R u107 Z542 107),(R Z4434 u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1500,(R (R Z5509 u87 87) u90 90),Z1500,Z1500⟩,⟨(R u107 Z2275 107),Z6797,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7633 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4716 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1644 16),Z5659,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2512 113),Z7189,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3274,Z7772,Z3274,Z3274⟩⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R Z5015 u96 96),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u109 Z1925 109),(R Z5782 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z7421,Z2681,Z2681⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1097 22),Z5022,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1949,Z5791,Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z7426,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3882,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1308,(R Z5270 u96 96),Z1308,Z1308⟩,⟨Z2089,Z6368,Z2089,Z2089⟩,⟨Z2854,(R Z7522 u92 92),Z2854,Z2854⟩⟩,⟨⟨(R u107 Z554 107),(R Z4449 u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1506,(R Z5521 u87 87),Z1506,Z1506⟩,⟨(R u45 Z2300 45),Z6809,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3044 107),(R Z7644 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z883,Z4925,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5666 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),Z7194,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3295 124),Z7777,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,Z5046,Z1155,Z1155⟩,⟨Z1990,Z5831,Z1990,Z1990⟩,⟨Z2772,(R Z7444 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z310 8),Z4106,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1324,Z5299,Z1324,Z1324⟩,⟨Z2178,(R Z6454 u92 92),Z2178,Z2178⟩,⟨Z2873,Z7569,Z2873,Z2873⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4514 u96 96),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1532,(R Z5558 u87 87),Z1532,Z1532⟩,⟨(R u109 Z2323 109),(R Z6839 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3108 45),Z7668,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z984 u87 87),Z4944,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1782,Z5704,Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R Z7228 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3413,Z7800,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z88,Z88⟩,⟨Z1206,(R (R Z5225 u87 87) u96 96),Z1206,Z1206⟩,⟨Z2046,Z5978,Z2046,Z2046⟩,⟨Z2807,Z7462,Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4240,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1409 u92 92),(R Z5347 u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),Z6590,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,(R Z7596 u92 92),Z2889,Z2889⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4571 u96 96),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1584,(R (R Z5598 u90 90) u96 96),Z1584,Z1584⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6869,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3181,(R Z7689 u92 92),Z3181,Z3181⟩⟩,⟨⟨Z1001,(R Z4980 u90 90),Z1001,Z1001⟩,⟨Z1851,(R Z5745 u126 126),Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R Z7256 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3519,Z7845,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3842,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),Z5247,(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2063,Z6230,Z2063,Z2063⟩,⟨(R Z2838 u87 87),Z7483,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4400 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1468,Z5392,Z1468,Z1468⟩,⟨(R u43 Z2244 43),Z6780,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2965,Z7617,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z784 16),Z4670,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5633 u90 90),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R Z2484 u80 80),Z7112,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3258,(R Z7735 u92 92),Z3258,Z3258⟩⟩,⟨⟨Z1028,Z5001,Z1028,Z1028⟩,⟨Z1884,(R Z5768 u96 96),Z1884,Z1884⟩,⟨(R u124 Z2662 124),Z7405,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1104 22),Z5029,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z1967 u6 6),Z5807,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2719 113),Z7430,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1312,(R (R Z5275 u96 96) u126 126),Z1312,Z1312⟩,⟨(R Z2099 u72 72),(R Z6410 u92 92),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2858,Z7532,Z2858,Z2858⟩⟩,⟨⟨Z565,(R Z4456 u90 90),Z565,Z565⟩,⟨Z1514,(R (R Z5532 u87 87) u96 96),Z1514,Z1514⟩,⟨(R u45 Z2309 45),Z6814,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3083 124),(R Z7651 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z4929,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1754,(R Z5671 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z7201,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,Z7782,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,(R Z5052 u126 126),Z1161,Z1161⟩,⟨Z2018,Z5843,Z2018,Z2018⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7449 u92 92),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4120,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1330,Z5306,Z1330,Z1330⟩,⟨Z2202,Z6470,Z2202,Z2202⟩,⟨Z2877,Z7573,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4550,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1572,(R (R Z5570 u87 87) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z6846 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),Z7674,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z989,(R Z4950 u126 126),Z989,Z989⟩,⟨(R u43 Z1802 43),(R Z5710 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),(R Z7238 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,Z7822,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1210,(R Z5231 u87 87),Z1210,Z1210⟩,⟨Z2050,Z6005,Z2050,Z2050⟩,⟨Z2813,Z7466,Z2813,Z2813⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z4252,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1414,(R Z5363 u96 96),Z1414,Z1414⟩,⟨(R u107 Z2230 107),Z6600,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2893,Z7600,Z2893,Z2893⟩⟩,⟨⟨Z724,(R (R Z4582 u96 96) u126 126),Z724,Z724⟩,⟨Z1588,(R (R Z5608 u90 90) u96 96),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6873,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3211,(R Z7695 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z1005,(R Z4984 u90 90),Z1005,Z1005⟩,⟨Z1862,(R Z5754 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z7263,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3539⟩⟩,⟨⟨⟨Z175,Z3861,Z175,Z175⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),Z5251,(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,⟨(R u8 Z2067 8),Z6302,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2842,Z7489,Z2842,Z2842⟩⟩,⟨⟨Z500,(R (R Z4414 u87 87) u126 126),Z500,Z500⟩,⟨Z1490,Z5403,Z1490,Z1490⟩,⟨(R u43 Z2251 43),Z6786,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2986 124),Z7622,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4694,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u16 Z1631 16),(R Z5643 u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),Z7138,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(R Z7739 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z1037 u92 92),Z5007,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1888,(R Z5773 u96 96),Z1888,Z1888⟩,⟨(R u124 Z2668 124),(R Z7413 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1113 22),(R Z5034 u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u70 Z1976 70),Z5817,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2731,(R Z7434 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),(R Z4070 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,Z5286,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6422,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2862,Z7536,Z2862,Z2862⟩⟩,⟨⟨(R u16 Z582 16),(R Z4468 u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1519,(R (R Z5543 u87 87) u96 96),Z1519,Z1519⟩,⟨(R u109 Z2314 109),Z6820,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3095 124),Z7655,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z936,Z4933,Z936,Z936⟩,⟨Z1769,Z5683,Z1769,Z1769⟩,⟨(R u49 Z2525 49),Z7216,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3333,Z7787,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1165,(R Z5198 u96 96),Z1165,Z1165⟩,⟨Z2026,Z5853,Z2026,Z2026⟩,⟨Z2790,Z7453,Z2790,Z2790⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4208,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1368,(R (R Z5330 u87 87) u96 96),Z1368,Z1368⟩,⟨(R u43 Z2212 43),Z6478,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2881,Z7577,Z2881,Z2881⟩⟩,⟨⟨(R u109 Z657 109),(R Z4560 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,(R Z5580 u87 87),Z1576,Z1576⟩,⟨(R u45 Z2332 45),Z6852,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3151 109),Z7679,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z993,(R Z4970 u87 87),Z993,Z993⟩,⟨(R u107 Z1827 107),(R (R Z5715 u96 96) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z7244,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,Z7833,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5238 u90 90),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2054,Z6028,Z2054,Z2054⟩,⟨Z2819,Z7471,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z440 65),Z4278,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,(R Z5376 u96 96),Z1419,Z1419⟩,⟨(R u107 Z2235 107),Z6698,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2921 113),Z7604,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z764,Z4602,Z764,Z764⟩,⟨Z1592,(R (R Z5612 u90 90) u96 96),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7069,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3235,Z7702,Z3235,Z3235⟩⟩,⟨⟨Z1009,(R (R Z4989 u90 90) u126 126),Z1009,Z1009⟩,⟨Z1873,(R (R Z5759 u96 96) u126 126),Z1873,Z1873⟩,⟨(R Z2649 u60 60),Z7289,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3569⟩⟩,⟨⟨⟨Z182,Z3874,Z182,Z182⟩,⟨Z1275,(R Z5256 u126 126),Z1275,Z1275⟩,⟨Z2076,Z6316,Z2076,Z2076⟩,⟨Z2846,(R Z7502 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z522 43),(R Z4424 u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1496,(R Z5413 u126 126),Z1496,Z1496⟩,⟨(R u107 Z2272 107),Z6790,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3018 43),Z7628,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4706,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1639 16),(R (R Z5652 u90 90) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2509 113),Z7142,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3268,(R Z7764 u92 92),Z3268,Z3268⟩⟩,⟨⟨Z1042,(R Z5012 u96 96),Z1042,Z1042⟩,⟨(R u45 Z1904 45),(R Z5778 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2673,Z7418,Z2673,Z2673⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,(R Z5040 u126 126),Z1151,Z1151⟩,⟨(R u70 Z1985 70),(R Z5826 u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u22 Z2750 22),Z7440,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z300,(R Z4084 u96 96),Z300,Z300⟩,⟨Z1320,Z5293,Z1320,Z1320⟩,⟨Z2155,Z6436,Z2155,Z2155⟩,⟨Z2867,Z7551,Z2867,Z2867⟩⟩,⟨⟨(R Z613 u80 80),Z4494,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u22 Z1524 22),(R (R Z5547 u87 87) u96 96),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u109 Z2319 109),Z6825,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7659,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z959,(R Z4939 u90 90),Z959,Z959⟩,⟨Z1775,Z5698,Z1775,Z1775⟩,⟨(R u49 Z2530 49),Z7223,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,Z7792,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3767,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1173,Z5207,Z1173,Z1173⟩,⟨Z2038,(R Z5864 u126 126),Z2038,Z2038⟩,⟨Z2797,Z7457,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z360 8),Z4228,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1383,(R Z5336 u87 87),Z1383,Z1383⟩,⟨(R u43 Z2222 43),(R Z6548 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,Z7587,Z2885,Z2885⟩⟩,⟨⟨(R u109 Z664 109),(R Z4566 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1580,(R (R Z5588 u90 90) u96 96),Z1580,Z1580⟩,⟨(R u109 Z2356 109),Z6863,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3174,Z7684,Z3174,Z3174⟩⟩,⟨⟨Z997,(R Z4975 u87 87),Z997,Z997⟩,⟨Z1837,Z5727,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z7249 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,Z7839,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1219,(R Z5242 u90 90),Z1219,Z1219⟩,⟨(R u8 Z2059 8),Z6156,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2834,Z7478,Z2834,Z2834⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4383 u87 87) u96 96),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1427,(R Z5381 u96 96),Z1427,Z1427⟩,⟨(R u107 Z2239 107),Z6758,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),Z7611,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4632,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1617,(R Z5620 u90 90),Z1617,Z1617⟩,⟨Z2456,Z7095,Z2456,Z2456⟩,⟨Z3241,Z7729,Z3241,Z3241⟩⟩,⟨⟨Z1021,Z4995,Z1021,Z1021⟩,⟨Z1879,(R Z5763 u96 96),Z1879,Z1879⟩,⟨(R Z2653 u60 60),(R Z7401 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3581⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3878,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1302 u90 90),Z5264,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,Z6342,Z2081,Z2081⟩,⟨Z2850,Z7510,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z545 107),(R Z4438 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1501,(R (R (R Z5511 u87 87) u90 90) u96 96),Z1501,Z1501⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6800,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7634,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4720,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1647,Z5662,Z1647,Z1647⟩,⟨(R u113 Z2513 113),Z7190,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3278,Z7773,Z3278,Z3278⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5016 u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z5784 u96 96) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),Z7422,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27532 ok27532)
