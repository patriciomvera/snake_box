import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8892402629997261095088) (lf 6125057697579801018376) (lf 57349)) (node (lf 12550660251) (lf 3195253) (lf 12550660251) (lf 12550660251)) (node (lf 16845856947) (lf 113261241024540) (lf 16845856947) (lf 16845856947)) (node (lf 1630359) (lf 8265060179407863906358) (lf 1630359) (lf 1630359))) (node (node (lf 79791760605864921497911300) (lf 141304224719085) (lf 6789194530728616263694) (lf 79791760605864921497911300)) (node (lf 10847144912192639614982) (lf 12080930868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 918821190502776862) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 123159127523406) (lf 1843423) (lf 1843423))) (node (node (lf 113810124972175) (lf 3490065) (lf 828760198708920370) (lf 113810124972175)) (node (lf 11476983951) (lf 86871082516496) (lf 11476983951) (lf 11476983951)) (node (lf 51132458639373) (lf 864793387331960872) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443547813) (lf 1071979316391034894) (lf 16443547813) (lf 16443547813))) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 8781695105466144456742) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 9371657641756916432920) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858316945) (lf 12483657786) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127590573) (lf 1099000916034355242) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1597575) (lf 68727329169461) (lf 6789194527430081380360) (lf 1597575)) (node (lf 10805829775) (lf 3473791) (lf 10805829775) (lf 10805829775)) (node (lf 1423205655862738972) (lf 837769590141796380) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 761931) (lf 9371810782835944980538) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 17249067255) (lf 1062937482922655764) (lf 1006739467)) (node (lf 26940786647049) (lf 927847081589628992) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 8264952079822667284510) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005191888) (lf 1004384089891045384) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 44533509398537) (lf 3440927) (lf 140753461575790) (lf 44533509398537)) (node (lf 1369155863667154984) (lf 918828891647868944) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 130306960629957) (lf 12885426216) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 122606553661476) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3440975) (lf 8560172052492199690288) (lf 1237015)) (node (lf 1499191) (lf 7084387477402337886232) (lf 1499191) (lf 1499191)) (node (lf 132506252353681) (lf 1144027566593523790) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194347) (lf 1071979318806954034) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4630683653) (lf 1135041811574325428) (lf 9002947931467330224136) (lf 4630683653)) (node (lf 1008911880453079184) (lf 286748) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 2089147) (lf 900825483422728220) (lf 2089147) (lf 2089147)) (node (lf 2056415) (lf 113262583201856) (lf 2056415) (lf 2056415))) (node (node (lf 15944059559941) (lf 1157564759124345024) (lf 9002839851673342902292) (lf 15944059559941)) (node (lf 11611234443) (lf 1135039055815114819) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 8265069173412979130398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990885) (lf 1099000913752653832) (lf 1990885) (lf 1990885))) (node (node (lf 97317584773261) (lf 3195179) (lf 8781451909986754379812) (lf 97317584773261)) (node (lf 92484965266054652776169490) (lf 105562780467216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465358) (lf 1144027563506122792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 1004393987374891044) (lf 1925227) (lf 1925227))) (node (node (lf 31337759285257) (lf 3391835) (lf 8560172056890246201400) (lf 31337759285257)) (node (lf 16577388723) (lf 131951596797976) (lf 16577388723) (lf 16577388723)) (node (lf 102762089264516544363790356) (lf 8264979113515059462196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 140752455336016) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2617368583) (lf 16980599027) (lf 1062937482385784844) (lf 2617368583)) (node (lf 10773348921001831055364) (lf 105564055535656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115288670369) (lf 13825064988) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820701) (lf 8855446071655795523656) (lf 6241820701) (lf 6241820701))) (node (node (lf 918828891447050372) (lf 3383707) (lf 1071946882005975076) (lf 918828891447050372)) (node (lf 792728653582860428) (lf 837748699420655632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262142083443769480) (lf 837768490630152232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258181) (lf 1099000914021089292) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3522871) (lf 1153049058962374692) (lf 10134659219)) (node (lf 8929061900174174208146) (lf 123154966773776) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192783) (lf 918833291573428276) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 1004403883113906214) (lf 1941613) (lf 1941613))) (node (node (lf 119307280490633) (lf 3211625) (lf 1153052362329145452) (lf 119307280490633)) (node (lf 106115288719541) (lf 102258474024988) (lf 106115288719541) (lf 106115288719541)) (node (lf 974919) (lf 123157382692916) (lf 974919) (lf 974919)) (node (lf 132507192107185) (lf 720654014831771656) (lf 132507192107185) (lf 132507192107185))))) (node (node (node (node (lf 90119) (lf 1990771) (lf 8560027915313891016712) (lf 90119)) (node (lf 15944730714125) (lf 3342709) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362559541) (lf 1409052) (lf 4362559541) (lf 4362559541)) (node (lf 6510288981) (lf 9298113876334496874550) (lf 6510288981) (lf 6510288981))) (node (node (lf 84122371432583) (lf 1153060609606975724) (lf 8781478919489890746382) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 12215148598) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 1080950779504033822) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 123159530176596) (lf 1843297) (lf 1843297))) (node (node (lf 13892837519) (lf 3277077) (lf 1098979474886524984) (lf 13892837519)) (node (lf 16040419471) (lf 864770297587630096) (lf 16040419471) (lf 16040419471)) (node (lf 100344237589254090412032012) (lf 954865381221548072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944167) (lf 122606285127700) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190675) (lf 3293509) (lf 7674674290458467172394) (lf 99516071190675)) (node (lf 99517816152213) (lf 10200875032) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353743) (lf 918844286689706056) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855504637150434525356) (lf 1004403883784994864) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1335443) (lf 13724936101521842143284) (lf 6789203534629336137736) (lf 1335443)) (node (lf 106113677910169) (lf 79169333821456) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953542815) (lf 1008906378532012060) (lf 12953542815) (lf 12953542815)) (node (lf 1007699) (lf 113262180548666) (lf 1007699) (lf 1007699))) (node (node (lf 5033517067) (lf 9445881521099734106334) (lf 6567779561946705330196) (lf 5033517067)) (node (lf 57727112224777) (lf 13087801408) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 100066161770526) (lf 13893165191) (lf 13893165191)) (node (lf 9445746397715736690848) (lf 1004396184519131144) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 10035389090457605734408) (lf 3178789) (lf 7674593222366639472676) (lf 10035389090457605734408)) (node (lf 12953460909) (lf 1144008873016803344) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 1008916274136809512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129453998121) (lf 122607493185586) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080563207) (lf 3375445) (lf 8781587024572645507120) (lf 2080563207)) (node (lf 31339772698647) (lf 7822284261949826400280) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609906966672) (lf 16107536496) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114734831) (lf 950373882933149752) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 11074084997) (lf 17114783987) (lf 1153049057083326472) (lf 11074084997)) (node (lf 319523) (lf 86864103235614) (lf 319523) (lf 319523)) (node (lf 17114259615) (lf 12885426204) (lf 17114259615) (lf 17114259615)) (node (lf 1728667) (lf 131954281152576) (lf 1728667) (lf 1728667))) (node (node (lf 9887797112474035109892) (lf 3162371) (lf 1153035863748902932) (lf 9887797112474035109892)) (node (lf 15772115115) (lf 17046986878) (lf 15772115115) (lf 15772115115)) (node (lf 128106595147913) (lf 123155906297886) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990887) (lf 122606285062156) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559497) (lf 3326251) (lf 8560118002699601379364) (lf 114910844559497)) (node (lf 102816619602099) (lf 7600959357463881646096) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 1144030862041055272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960491) (lf 1004400584444756004) (lf 7449960491) (lf 7449960491))) (node (node (lf 84628054252196339615170568) (lf 3375457) (lf 8781587028970692018232) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 94568603435036) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 8265006135112823734324) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 140753059438696) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11208302727) (lf 17114816747) (lf 7674638245168773726220) (lf 11208302727)) (node (lf 125906229502117) (lf 1335336) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027619828400288) (lf 1135023662652096540) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101305045) (lf 139651399532616) (lf 15101305045) (lf 15101305045))) (node (node (lf 43431850270731) (lf 3293449) (lf 1044926383753330726) (lf 43431850270731)) (node (lf 1062944631225090188) (lf 1008885487810871312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893214411) (lf 1008905279020367912) (lf 13893214411) (lf 13893214411)) (node (lf 7315693605) (lf 122606285078542) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013756563) (lf 3195197) (lf 1153055656032239652) (lf 12013756563)) (node (lf 3557187621) (lf 83565568294936) (lf 3557187621) (lf 3557187621)) (node (lf 62127843418185) (lf 12081004596) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429788191944845590604) (lf 1062972118746890278) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7969714099905612644488) (lf 3195245) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565532897460) (lf 113254932480028) (lf 105565532897460) (lf 105565532897460)) (node (lf 1777875) (lf 138550545711156) (lf 1777875) (lf 1777875)) (node (lf 141303419363505) (lf 8781289765007005958152) (lf 141303419363505) (lf 141303419363505))))) (node (node (node (node (lf 1106053) (lf 16577896691) (lf 6789149491433807593480) (lf 1106053)) (node (lf 10478164980977407000588) (lf 3219847) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389091381) (lf 864790088797028380) (lf 8389091381) (lf 8389091381)) (node (lf 6510288921) (lf 138550679928886) (lf 6510288921) (lf 6510288921))) (node (node (lf 110511187435657) (lf 1153060609204256988) (lf 8781695092272004923406) (lf 110511187435657)) (node (lf 57727112241189) (lf 927848738104918074) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 810742501530304542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 131956428636256) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 26939175854093) (lf 3424537) (lf 1071964474192019524) (lf 26939175854093)) (node (lf 1958031) (lf 954842291477217296) (lf 1958031) (lf 1958031)) (node (lf 114912724082829) (lf 1135009369000722472) (lf 114912724082829) (lf 114912724082829)) (node (lf 6912794663) (lf 1004399483859370004) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 3424585) (lf 8560226092389193351210) (lf 117108257235077)) (node (lf 134702591025317) (lf 837764098891923480) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 927853684967718988) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 1044957720908464176) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 872488965) (lf 139104664461525) (lf 8707691939896383438856) (lf 872488965)) (node (lf 123708011454623) (lf 13087473688) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341559) (lf 900822184887795740) (lf 17114341559) (lf 17114341559)) (node (lf 1007643) (lf 9371954898024021098554) (lf 1007643) (lf 1007643))) (node (node (lf 13624254603) (lf 141304358904033) (lf 1153011674492731412) (lf 13624254603)) (node (lf 57728185999369) (lf 13423370312) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 8264979101420431556638) (lf 57729259987013) (lf 57729259987013)) (node (lf 827459) (lf 1004403881100640264) (lf 827459) (lf 827459))) (node (node (lf 114908697059469) (lf 3309861) (lf 1153012775078117412) (lf 114908697059469)) (node (lf 16174686353) (lf 7084369458605781860368) (lf 16174686353) (lf 16174686353)) (node (lf 8707854107422429315212) (lf 13690830888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 127558315409512) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268893319) (lf 3490133) (lf 1153051258790969392) (lf 10268893319)) (node (lf 11437512781245968597014) (lf 109961363914776) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1745107) (lf 17047060606) (lf 1745107) (lf 1745107)) (node (lf 16040943823) (lf 1071979319209607224) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 13221601413) (lf 1144050111280365750) (lf 8781289767206029213708) (lf 13221601413)) (node (lf 1368227) (lf 810737553727979550) (lf 1368227) (lf 1368227)) (node (lf 4362543153) (lf 13422362652) (lf 4362543153) (lf 4362543153)) (node (lf 9224371956932425629850) (lf 7600977402648716738632) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95117487743109) (lf 3252619) (lf 747687708834709540) (lf 95117487743109)) (node (lf 130304007577771) (lf 684626310882066448) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 139648580960286) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925315) (lf 1004399483322499084) (lf 1925315) (lf 1925315))) (node (node (lf 7674638256168252850316) (lf 3260721) (lf 1153022670682914852) (lf 7674638256168252850316)) (node (lf 133603213615283) (lf 7600977371862391160848) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712209) (lf 1144037459110920232) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 1044957720103157796) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122774184073) (lf 3490145) (lf 1153049060304551992) (lf 84122774184073)) (node (lf 35737953558569) (lf 900806791724777500) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 9371810779537410097204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129454063665) (lf 140753462091886) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 13356032135) (lf 9372081034555501134010) (lf 9002947933666353479692) (lf 13356032135)) (node (lf 1026915284114751620) (lf 139651063988264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 16107044892) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 116561923440716) (lf 16980353237) (lf 16980353237))) (node (node (lf 43432789794827) (lf 3244301) (lf 140748898172970) (lf 43432789794827)) (node (lf 11879669903) (lf 1143993478645252112) (lf 11879669903) (lf 11879669903)) (node (lf 13893197963) (lf 837769590141796392) (lf 13893197963) (lf 13893197963)) (node (lf 15906709733) (lf 1004399483456716814) (lf 15906709733) (lf 15906709733))) (node (node (lf 46730922074131) (lf 3350935) (lf 7674674288259443916838) (lf 46730922074131)) (node (lf 3825639461) (lf 900803493189877784) (lf 3825639461) (lf 3825639461)) (node (lf 62127843418129) (lf 1080963977670688822) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127639757) (lf 1004399485335765034) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7969822190145161560200) (lf 3342701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105565532881048) (lf 327708) (lf 105565532881048) (lf 105565532881048)) (node (lf 1777815) (lf 8264979114614571089974) (lf 1777815) (lf 1777815)) (node (lf 132507057856689) (lf 738678308946083848) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 1597573) (lf 16577880243) (lf 8781397851398063046664) (lf 1597573)) (node (lf 1288081172555055118) (lf 3359103) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 8389140509) (lf 1080962874132037660) (lf 8389140509) (lf 8389140509)) (node (lf 14564368537) (lf 7600923351756606799930) (lf 14564368537) (lf 14564368537))) (node (node (lf 900803497552822404) (lf 1720444884832075870) (lf 792721505279934484) (lf 900803497552822404)) (node (lf 31338833174537) (lf 12482723875) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 11544018974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890896033) (lf 139654083887216) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 44533509398543) (lf 3440925) (lf 1062977066146562152) (lf 44533509398543)) (node (lf 62126769446953) (lf 1134986279256391696) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306155323589) (lf 927847081589604392) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257831) (lf 1044957719029415956) (lf 15638257831) (lf 15638257831))) (node (node (lf 954846693886673028) (lf 3457357) (lf 1153019372953288752) (lf 954846693886673028)) (node (lf 1098979476296319140) (lf 98966247473176) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 132505178579089) (lf 1144026467081896012) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503584177088541573222) (lf 140752455073840) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 1409392645) (lf 1135041812513980628) (lf 7674728314962298044424) (lf 1409392645)) (node (lf 123708011454609) (lf 98966985670684) (lf 123708011454609) (lf 123708011454609)) (node (lf 1532087) (lf 1080966172666970140) (lf 1532087) (lf 1532087)) (node (lf 1810635) (lf 109964048269376) (lf 1810635) (lf 1810635))) (node (node (lf 11476885643) (lf 141304224686273) (lf 6789203541226405904404) (lf 11476885643)) (node (lf 1342130965958639626) (lf 15033720928) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 57729259970569) (lf 8265042151815214858270) (lf 57729259970569) (lf 57729259970569)) (node (lf 942187) (lf 1004417075240370184) (lf 942187) (lf 942187))) (node (node (lf 114909770817679) (lf 3227943) (lf 8560081973902582349860) (lf 114909770817679)) (node (lf 132504104607889) (lf 7379562399781945344016) (lf 132504104607889) (lf 132504104607889)) (node (lf 61028331806735) (lf 1008919572671741992) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461640) (lf 134155385176180) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671546503) (lf 3424599) (lf 9002839868166017318962) (lf 10671546503)) (node (lf 101717107957911) (lf 113259898847256) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 100067638165556) (lf 1744981) (lf 1744981)) (node (lf 17114718415) (lf 1099000917779185732) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 7231862348606289805445) (lf 8523833459) (lf 792721504743063564) (lf 7231862348606289805445)) (node (lf 55528894308389) (lf 13087522846) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559289) (lf 1008918473160097820) (lf 17248559289) (lf 17248559289)) (node (lf 8389402717) (lf 8265069196502723313736) (lf 8389402717) (lf 8389402717))) (node (node (lf 774698310208405636) (lf 3350935) (lf 882795697656070180) (lf 774698310208405636)) (node (lf 97318390243469) (lf 79167521783824) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 116559775957032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8929278100447367282850) (lf 1004417075508805644) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1543675923) (lf 3227955) (lf 8781587017975575740452) (lf 1543675923)) (node (lf 133603213598867) (lf 8855364976076177129488) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523155985) (lf 1144052852273938472) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943787) (lf 140752454975524) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954912905) (lf 3228003) (lf 1153051260133146692) (lf 88520954912905)) (node (lf 35737953542169) (lf 10603446300) (lf 35737953542169) (lf 35737953542169)) (node (lf 729111) (lf 9298077846437966217268) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 6493884492663606050824) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 40133852274697) (lf 8389566557) (lf 1062937482520002574) (lf 40133852274697)) (node (lf 10846928731713944436742) (lf 123158389948512) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 55531042086981) (lf 819741997224230942) (lf 55531042086981) (lf 55531042086981)) (node (lf 794719) (lf 138552156323916) (lf 794719) (lf 794719))) (node (node (lf 9731956875) (lf 3293455) (lf 1044931881311469616) (lf 9731956875)) (node (lf 1450127) (lf 6715326490739862650896) (lf 1450127) (lf 1450127)) (node (lf 42336231399437) (lf 1008906378532012072) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443613413) (lf 1004410478573158414) (lf 16443613413) (lf 16443613413))) (node (node (lf 46730922074117) (lf 3473729) (lf 1153022670817132582) (lf 46730922074117)) (node (lf 64325255864357) (lf 1134990677302804504) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 918836590108311610) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091597) (lf 1004417077522071594) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080595979) (lf 3375473) (lf 2080595979) (lf 2080595979)) (node (lf 8254873643) (lf 100067101294620) (lf 8254873643) (lf 8254873643)) (node (lf 1827015) (lf 105565330604086) (lf 1827015) (lf 1827015)) (node (lf 141303419314353) (lf 936836692550746120) (lf 141303419314353) (lf 141303419314353)))))) (node (node (node (node (node (lf 90117) (lf 9445818464107209818288) (lf 6493992579054663139336) (lf 90117)) (node (lf 12550627475) (lf 3228021) (lf 12550627475) (lf 12550627475)) (node (lf 12550758555) (lf 116559775957020) (lf 12550758555) (lf 12550758555)) (node (lf 2023575) (lf 112162400469046) (lf 2023575) (lf 2023575))) (node (node (lf 79791760605869319544422404) (lf 141304224653533) (lf 7674638246268285353998) (lf 79791760605869319544422404)) (node (lf 12282290311) (lf 13087703092) (lf 12282290311) (lf 12282290311)) (node (lf 125907840344261) (lf 927828389891735582) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827023) (lf 131955220676686) (lf 1827023) (lf 1827023))) (node (node (lf 13892722831) (lf 3178773) (lf 1098976176351641650) (lf 13892722831)) (node (lf 16040419495) (lf 9371657637358869921808) (lf 16040419495) (lf 16040419495)) (node (lf 59928551661581) (lf 900822184887795752) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 1099000914155307022) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840614172431630340) (lf 3195205) (lf 1153049059096592422) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 837753097467265048) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573321) (lf 1135009372222488634) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127393965) (lf 140752455024682) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1204363) (lf 13724936101522781798452) (lf 7674638242969750470664) (lf 1204363)) (node (lf 10671579279) (lf 3506559) (lf 10671579279) (lf 10671579279)) (node (lf 1423205656265392156) (lf 900819985864507420) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 1007709) (lf 109963645616186) (lf 1007709) (lf 1007709))) (node (node (lf 2885787659) (lf 17249067247) (lf 1071944682177413140) (lf 2885787659)) (node (lf 57727649128485) (lf 954870336271843392) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 98966650126366) (lf 15503794375) (lf 15503794375)) (node (lf 8302034753247350751392) (lf 122606285029384) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10035389073414974177288) (lf 3473695) (lf 6272640672762163413028) (lf 10035389073414974177288)) (node (lf 1369155862660448272) (lf 1080958478233501712) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 121509793800333) (lf 1135012667535654952) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 122606687879206) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080579607) (lf 3457359) (lf 1153029268558086192) (lf 2080579607)) (node (lf 31339772796967) (lf 7822257240352062128152) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906966728) (lf 1080980470345105492) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735783) (lf 1099000916571226162) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 4630814725) (lf 2023543) (lf 1153035862943596552) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 1335324) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114292383) (lf 927847081589604380) (lf 17114292383) (lf 17114292383)) (node (lf 1826971) (lf 9298086860234290741312) (lf 1826971) (lf 1826971))) (node (node (lf 42333143965709) (lf 1157564759124213952) (lf 1153022669609173012) (lf 42333143965709)) (node (lf 15772000427) (lf 1135039060579942512) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 113260301500446) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 140752454746120) (lf 1876163) (lf 1876163))) (node (node (lf 114909770817677) (lf 3244331) (lf 9002812838871671652388) (lf 114909770817677)) (node (lf 92487031319406406334308386) (lf 9298023783451228373008) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929432590) (lf 1008922871206674472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 1004396186398179364) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330428896601853558792) (lf 3440987) (lf 1153029269094957112) (lf 10330428896601853558792)) (node (lf 12282290327) (lf 138548666662936) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726248130400632852) (lf 102266661453876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 1062977070374420584) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4765048839) (lf 16980599019) (lf 140748226920460) (lf 4765048839)) (node (lf 88255274414891845003001860) (lf 109964249595944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197695665) (lf 1135020364117164060) (lf 141300197695665) (lf 141300197695665)) (node (lf 8389369933) (lf 123158724870216) (lf 8389369933) (lf 8389369933))) (node (node (lf 918828891648401540) (lf 3178761) (lf 1098968479770247204) (lf 918828891648401540)) (node (lf 1062946280693907620) (lf 864770297587531792) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443753096) (lf 864790088797028392) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258149) (lf 140746884276236) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403094675) (lf 3227961) (lf 8781713118765142343716) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 131951059927056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 927840490828185652) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930637) (lf 1004410480183771174) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 101715631349897) (lf 3228009) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107974297) (lf 105557411561500) (lf 101717107974297) (lf 101717107974297)) (node (lf 581655) (lf 9298167918430513791028) (lf 581655) (lf 581655)) (node (lf 141303419363561) (lf 6493893499862860808200) (lf 141303419363561) (lf 141303419363561))))) (node (node (node (node (lf 155655) (lf 8255348851) (lf 8781388844198808289288) (lf 155655)) (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (node (lf 4362559517) (lf 138550008840220) (lf 4362559517) (lf 4362559517)) (node (lf 5973385289) (lf 123157516910646) (lf 5973385289) (lf 5973385289))) (node (node (lf 110510650499207) (lf 1153060609606975708) (lf 8781532962685419290638) (lf 110510650499207)) (node (lf 26940786663461) (lf 12214362166) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 10603528222) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332555800657) (lf 131955623329876) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7600770206283894702214) (lf 3293461) (lf 140749837697080) (lf 7600770206283894702214)) (node (lf 1368207) (lf 900799095143464976) (lf 1368207) (lf 1368207)) (node (lf 100344827885064449117683724) (lf 1008908577555300392) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274535) (lf 950349691261059092) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235091) (lf 3342661) (lf 8707691958588081111082) (lf 117108257235091)) (node (lf 134702322573477) (lf 1134990677302902808) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085573265) (lf 1080973873275338824) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368015970476) (lf 950367285326413872) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 1597587) (lf 139104664576213) (lf 7674647250169005228040) (lf 1597587)) (node (lf 123705863954585) (lf 13087408144) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341563) (lf 12214255644) (lf 17114341563) (lf 17114341563)) (node (lf 679963) (lf 116560715481146) (lf 679963) (lf 679963))) (node (node (lf 9597722763) (lf 141304359002353) (lf 6789140490831622602772) (lf 9597722763)) (node (lf 31339370061833) (lf 1135014321366990912) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503777927) (lf 9297978755151535980574) (lf 15503777927) (lf 15503777927)) (node (lf 843877) (lf 1004399483054063624) (lf 843877) (lf 843877))) (node (node (lf 79724190736521) (lf 3195173) (lf 8560036937906308562980) (lf 79724190736521)) (node (lf 11879686289) (lf 7084360451406527102992) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 13422362664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282160193960349040680) (lf 122607895838776) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3691241495) (lf 3391829) (lf 9002947953457562779696) (lf 3691241495)) (node (lf 65424767508519) (lf 105563317338136) (lf 65424767508519) (lf 65424767508519)) (node (lf 8855446076609906933904) (lf 1135039059036438640) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194319) (lf 1004417078461595704) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 13221568645) (lf 16577880247) (lf 720654015100207116) (lf 13221568645)) (node (lf 352291) (lf 86865915215902) (lf 352291) (lf 352291)) (node (lf 2089119) (lf 1144019866924613660) (lf 2089119) (lf 2089119)) (node (lf 2056395) (lf 138551351017536) (lf 2056395) (lf 2056395))) (node (node (lf 95117487743115) (lf 3187075) (lf 1153049057888632852) (lf 95117487743115)) (node (lf 8633913990596238000266) (lf 17047249022) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 131951999451166) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892547) (lf 1004392886252634124) (lf 1892547) (lf 1892547))) (node (node (lf 114910844690577) (lf 3178801) (lf 8707691955289546227748) (lf 114910844690577)) (node (lf 100617462112403) (lf 8265042144118633463824) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297806) (lf 1080987063388209192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7181262891) (lf 1004403882979688484) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330573028832560988168) (lf 3408225) (lf 1153035866164822072) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 810734797835190300) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 8855301945472603127860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 1071986468652433516) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13355786375) (lf 17114816699) (lf 1153018271025725452) (lf 13355786375)) (node (lf 125906229436549) (lf 548904) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 15033171996) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 8265069198701746569292) (lf 15101305037) (lf 15101305037))) (node (node (lf 17043571204103) (lf 3326217) (lf 1062940782262845478) (lf 17043571204103)) (node (lf 1062946280693858444) (lf 1080943082922541072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15772262603) (lf 1080962874132037672) (lf 15772262603) (lf 15772262603)) (node (lf 7852564549) (lf 1004392886386851854) (lf 7852564549) (lf 7852564549))) (node (node (lf 7748434236364146507923) (lf 3244349) (lf 6789194543922755797030) (lf 7748434236364146507923)) (node (lf 3557187605) (lf 94568200765464) (lf 3557187605) (lf 3557187605)) (node (lf 44535388905489) (lf 1135006073687605300) (lf 44535388905489) (lf 44535388905489)) (node (lf 13429788193594314358860) (lf 1071979318001647654) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 7969822190145161576596) (lf 3244397) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 864792845495992472) (lf 116553870016540) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827033) (lf 139650057355316) (lf 1827033) (lf 1827033)) (node (lf 132507191877809) (lf 6789068426640514777096) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 1138821) (lf 16846332147) (lf 7674593206973476683784) (lf 1138821)) (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (node (lf 8389091357) (lf 918833285130780700) (lf 8389091357) (lf 8389091357)) (node (lf 5973286937) (lf 139650191573046) (lf 5973286937) (lf 5973286937))) (node (node (lf 684626317392527492) (lf 2089087) (lf 1153051256509267982) (lf 684626317392527492)) (node (lf 31339370061863) (lf 954870335869190202) (lf 31339370061863) (lf 31339370061863)) (node (lf 7822338331541218279556) (lf 837764099294576670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348688) (lf 138553498501216) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 44531361898509) (lf 3522841) (lf 140750643003460) (lf 44531361898509)) (node (lf 1071953479747289230) (lf 1008885487810969616) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130305886871749) (lf 1144016568389681192) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927463) (lf 950357387842568212) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 3457353) (lf 1153035865225297962) (lf 117110136316053)) (node (lf 134702591025301) (lf 11543969816) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912724066449) (lf 1080976072298594380) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574823) (lf 1062972119417978928) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 1409359877) (lf 139104664461493) (lf 8781478916191355863048) (lf 1409359877)) (node (lf 106113677861009) (lf 10939072540) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581215) (lf 918836583665713180) (lf 1581215) (lf 1581215)) (node (lf 104576584825608356753915930) (lf 131953878499386) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10403045515) (lf 141304358904001) (lf 1153012774004375572) (lf 10403045515)) (node (lf 1400875) (lf 13691805772) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 102265185058846) (lf 57729796874309) (lf 57729796874309)) (node (lf 827427) (lf 936823494854443016) (lf 827427) (lf 827427))) (node (node (lf 88520417992841) (lf 3326245) (lf 1153014974101405732) (lf 88520417992841)) (node (lf 106114751766673) (lf 100065222246416) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898083468) (lf 1135019264605519912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789388489) (lf 129756533358700) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12282175639) (lf 3539285) (lf 1153055656837546032) (lf 12282175639)) (node (lf 11437512780695877238806) (lf 8265060162915189489688) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 1144052855360962684) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 1099000916973879352) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 11074183301) (lf 2056315) (lf 6493920523659648335884) (lf 11074183301)) (node (lf 1400995) (lf 864780749256523806) (lf 1400995) (lf 1400995)) (node (lf 175926222979120) (lf 1135017065582231580) (lf 175926222979120) (lf 175926222979120)) (node (lf 1810525) (lf 8265060189303468556360) (lf 1810525) (lf 1810525))) (node (node (lf 112709673787525) (lf 3285391) (lf 792723705108496420) (lf 112709673787525)) (node (lf 95119232770189) (lf 7084234350616960499728) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 102266124582952) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925283) (lf 1004400582834143244) (lf 1925283) (lf 1925283))) (node (node (lf 7674638256168252850312) (lf 3309873) (lf 1153029267752779812) (lf 7674638256168252850312)) (node (lf 133602810945683) (lf 8265060158517142978576) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523156041) (lf 16107044904) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726059) (lf 1062972118612672548) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094462613) (lf 3514795) (lf 8781713129760258621496) (lf 101715094462613)) (node (lf 35737953558553) (lf 918821190502694940) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 109963242962996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 140753864745076) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 7305658333200028598407) (lf 2072701) (lf 1153035863212032012) (lf 7305658333200028598407)) (node (lf 1026919682161262724) (lf 98967590559796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 16912449564) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 8855446073854818779212) (lf 16980353229) (lf 16980353229))) (node (node (lf 43432789794823) (lf 3260685) (lf 828759099197292592) (lf 43432789794823)) (node (lf 16040468651) (lf 711647908646338576) (lf 16040468651) (lf 16040468651)) (node (lf 15772246155) (lf 864791188308672552) (lf 15772246155) (lf 15772246155)) (node (lf 16443580645) (lf 1004400582968360974) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190509587) (lf 3375425) (lf 8560118003799113007142) (lf 46731190509587)) (node (lf 3825639445) (lf 918817891967795224) (lf 3825639445) (lf 3825639445)) (node (lf 62128917192777) (lf 12215222326) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639725) (lf 1004400584847409194) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 138546786926620) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 102266795671606) (lf 1728711) (lf 1728711)) (node (lf 141303419347153) (lf 765699906710355976) (lf 141303419347153) (lf 141303419347153))))) (node (node (node (node (lf 1138823) (lf 16846315699) (lf 1153012773199069192) (lf 1138823)) (node (lf 1288081172555022350) (lf 3383707) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8389042205) (lf 12080021532) (lf 8389042205) (lf 8389042205)) (node (lf 15101272265) (lf 8265006138411358617658) (lf 15101272265) (lf 15101272265))) (node (node (lf 900803498022609030) (lf 1720444884563640414) (lf 801728704534691860) (lf 900803498022609030)) (node (lf 57728185999399) (lf 12483584058) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 1135001674701570078) (lf 1630279) (lf 1630279)) (node (lf 141302345441489) (lf 139654889193596) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 26939175837705) (lf 3522845) (lf 1071984265401319528) (lf 26939175837705)) (node (lf 62125695639569) (lf 1143993478645350416) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912724033677) (lf 954868679756480552) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577847527) (lf 1062972117538930708) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087250813074) (lf 3490125) (lf 7674674293757002055728) (lf 954862087250813074)) (node (lf 1098979476296319124) (lf 7379517368183718068248) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132506252353737) (lf 1080977171810222158) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503521126143666995278) (lf 1004403883919212594) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 2483134469) (lf 1135041812513980596) (lf 8560226073697495678984) (lf 2483134469)) (node (lf 864779649745617040) (lf 107214866432028) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12550856863) (lf 12482723868) (lf 12550856863) (lf 12550856863)) (node (lf 2056413) (lf 9298059838636526469184) (lf 2056413) (lf 2056413))) (node (node (lf 13624500363) (lf 141304224555201) (lf 7674647256766074994708) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 15033983072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485877828) (lf 109961766567966) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 106994141370981130044981282) (lf 1044957718224109576) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 88520417976457) (lf 3309863) (lf 1153018272636338212) (lf 88520417976457)) (node (lf 1080969475564863632) (lf 7600923328666862616592) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 61028197556239) (lf 1080977167783411752) (lf 61028197556239) (lf 61028197556239)) (node (lf 128108541542600) (lf 17181179987) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12282159239) (lf 3473751) (lf 1153022671622438962) (lf 12282159239)) (node (lf 135802102669491) (lf 8265096191712208519192) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045589) (lf 9297978767246163886132) (lf 64327672045589) (lf 64327672045589)) (node (lf 9372026984762366017742) (lf 140752455237700) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1105927) (lf 8523833451) (lf 828750301762093068) (lf 1105927)) (node (lf 55528088969221) (lf 1144003926154002462) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953460897) (lf 13690830876) (lf 12953460897) (lf 12953460897)) (node (lf 6510321693) (lf 8855365006862502707272) (lf 6510321693) (lf 6510321693))) (node (node (lf 918813498284261508) (lf 3416479) (lf 936838893184614436) (lf 918813498284261508)) (node (lf 130304007577765) (lf 94567663894544) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 131952938975272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876069) (lf 1044957718492545036) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 3359031) (lf 1153035864822644772) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 113259361976336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412361) (lf 819754099771097140) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846250155) (lf 1004396186532397094) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715631349909) (lf 3309923) (lf 1153049061915164752) (lf 101715631349909)) (node (lf 31339638497305) (lf 1134993975837704220) (lf 31339638497305) (lf 31339638497305)) (node (lf 974931) (lf 113261777895476) (lf 974931) (lf 974931)) (node (lf 132507192107241) (lf 6789032397843495747592) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 40134926016521) (lf 14020088513050675347548) (lf 1071944681774759950) (lf 40134926016521)) (node (lf 10847144912192706764834) (lf 1409059) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681079912863791333380) (lf 837756396002148382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778319) (lf 139651667968076) (lf 778319) (lf 778319))) (node (node (lf 87420906365063) (lf 3375377) (lf 1062946279820984368) (lf 87420906365063)) (node (lf 1958065) (lf 6862900443329807499280) (lf 1958065) (lf 1958065)) (node (lf 59928551710733) (lf 12214255656) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676933) (lf 1004417075643023374) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801155093) (lf 3506497) (lf 8560226090190170095654) (lf 46732801155093)) (node (lf 3557072917) (lf 1143997876691763224) (lf 3557072917) (lf 3557072917)) (node (lf 114912858317001) (lf 927843789363068986) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091565) (lf 1044957720505810986) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3959676955) (lf 3482023) (lf 3959676955) (lf 3959676955)) (node (lf 11585104749883086422042) (lf 102266124582940) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023647) (lf 9298023804341949300790) (lf 2023647) (lf 2023647)) (node (lf 141303419117745) (lf 1044923083607834632) (lf 141303419117745) (lf 141303419117745)))))) (node (node (node (node (node (lf 155653) (lf 9445818464106941382832) (lf 6789140484234552836104) (lf 155653)) (node (lf 12550627467) (lf 3277173) (lf 12550627467) (lf 12550627467)) (node (lf 16845856939) (lf 123156845821980) (lf 16845856939) (lf 16845856939)) (node (lf 9076798002143725928598) (lf 113261912113206) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 79791760605869320014209030) (lf 139104664527069) (lf 7674674275065304383502) (lf 79791760605869320014209030)) (node (lf 15503646887) (lf 878307492667850806) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342661) (lf 954849988058611742) (lf 112713432342661) (lf 112713432342661)) (node (lf 2089183) (lf 138552290541646) (lf 2089183) (lf 2089183))) (node (node (lf 13892706443) (lf 3195157) (lf 140749435043890) (lf 13892706443)) (node (lf 1400975) (lf 819734300642836496) (lf 1400975) (lf 1400975)) (node (lf 59929625468941) (lf 918836583665713192) (lf 59929625468941) (lf 59929625468941)) (node (lf 9003074085041038983332) (lf 140752454795278) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980840616371454885892) (lf 3227973) (lf 7674638261661448142890) (lf 83418980840616371454885892)) (node (lf 101716973740181) (lf 864774695634141208) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595529) (lf 1144016571477246010) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167116) (lf 1004400585250062384) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 1335435) (lf 13724904574675183108148) (lf 8560081958509419560968) (lf 1335435)) (node (lf 8191075032088930599054) (lf 3539327) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953542839) (lf 918834384642424860) (lf 12953542839) (lf 12953542839)) (node (lf 761883) (lf 112162668904506) (lf 761883) (lf 761883))) (node (node (lf 2885804043) (lf 17114816759) (lf 1098966279941685268) (lf 2885804043)) (node (lf 31338833158153) (lf 1008913531800387648) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 7379517371482252951582) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005191840) (lf 1004392885984198664) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 10035389090457605750796) (lf 3490079) (lf 6494001601647080685604) (lf 10035389090457605750796)) (node (lf 1369155863667154960) (lf 11543904272) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 130305886822541) (lf 1144019866924613672) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 122606956314666) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691192343) (lf 3490127) (lf 8560226095687728234544) (lf 3691192343)) (node (lf 31339772796951) (lf 102264782405656) (lf 31339772796951) (lf 31339772796951)) (node (lf 8265082710607389065360) (lf 14228488276) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192058063) (lf 140752455090226) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 9463472261) (lf 8523800691) (lf 8707908112678497615880) (lf 9463472261)) (node (lf 1008911880453030032) (lf 548892) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1499295) (lf 954868679756480540) (lf 1499295) (lf 1499295)) (node (lf 1728715) (lf 116561118134336) (lf 1728715) (lf 1728715))) (node (node (lf 9887580933094851559428) (lf 9482770506746634698944) (lf 7674728321559367811092) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 16912769148) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 8265096195010743402526) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876131) (lf 1004380791624548364) (lf 1876131) (lf 1876131))) (node (node (lf 97317584773257) (lf 3260715) (lf 1153019372147982372) (lf 97317584773257)) (node (lf 92487031301390908245950482) (lf 9371810759746200797200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644899552838074382) (lf 14227767336) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 1004399484933111844) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330573011789929414664) (lf 3539291) (lf 8560226100085774745656) (lf 10330573011789929414664)) (node (lf 16577388711) (lf 139648178307096) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726246480931749908) (lf 9297996781644673400884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913489) (lf 1071984269629177960) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 9597689991) (lf 16980598971) (lf 7674584201973245181964) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 123158389325864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197695649) (lf 1008922871206674460) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241755165) (lf 131954818023496) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3211529) (lf 140748495519780) (lf 1171471)) (node (lf 8707655931444491223180) (lf 900799095143366672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 900818886352863272) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 140752454778892) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013707411) (lf 3391803) (lf 1153051257985663012) (lf 12013707411)) (node (lf 1482805) (lf 138548129792016) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 1008905284121002036) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314408036) (lf 1004417077253636134) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 119309428007049) (lf 3342697) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 109955994943516) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 9371954894725486215220) (lf 974871) (lf 974871)) (node (lf 132507192074417) (lf 6789041405042750504968) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 155659) (lf 7852679219) (lf 1153011673687425032) (lf 155659)) (node (lf 1946378253) (lf 3449251) (lf 1946378253) (lf 1946378253)) (node (lf 8389140539) (lf 139649520484380) (lf 8389140539) (lf 8389140539)) (node (lf 5973385241) (lf 9298167919530025418806) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187370119) (lf 1153060609606910172) (lf 8781587005880947834894) (lf 110511187370119)) (node (lf 31338833174565) (lf 13087719478) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 1134993975837786142) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 138552693194836) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1187857) (lf 3375385) (lf 936856485370658884) (lf 1187857)) (node (lf 1958055) (lf 918813493921382416) (lf 1958055) (lf 1958055)) (node (lf 100344827939109294114947084) (lf 1080966172666970152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927751) (lf 1004393986301149204) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136283283) (lf 3375433) (lf 8781478934883053535274) (lf 117110136283283)) (node (lf 134702322573461) (lf 1143997876691861528) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595473) (lf 13423181896) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298240007367613317292) (lf 1004410480854859824) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 7158066364012550996100) (lf 139104664576181) (lf 7674674271766769500168) (lf 7158066364012550996100)) (node (lf 106113677910161) (lf 89620398538776) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581239) (lf 1135007169977434140) (lf 1581239) (lf 1581239)) (node (lf 1007691) (lf 123157785346106) (lf 1007691) (lf 1007691))) (node (node (lf 10403029131) (lf 141304359002337) (lf 7674584206371291693076) (lf 10403029131)) (node (lf 57728186064937) (lf 1144021520621748288) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 9371765731446508404766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876645) (lf 1004400582565707784) (lf 876645) (lf 876645))) (node (node (lf 88520417992845) (lf 3227941) (lf 8707610890496253411364) (lf 88520417992845)) (node (lf 16174686381) (lf 7527082309176361648144) (lf 16174686381) (lf 16174686381)) (node (lf 8707800064226900869260) (lf 927853678659469352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807456308923179341512744) (lf 122608701145156) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893331) (lf 3424597) (lf 1153035865627951152) (lf 10268893331)) (node (lf 11437512781245968695318) (lf 9298023787849274884120) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8855446076609772716176) (lf 1144046258291196016) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773485263) (lf 1044957721445335096) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 10000375941) (lf 17114783975) (lf 6493893502061884063756) (lf 10000375941)) (node (lf 417827) (lf 107212987236382) (lf 417827) (lf 417827)) (node (lf 1144019870952112286) (lf 927851479636181020) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1663131) (lf 139650862661696) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787531) (lf 3219847) (lf 1153051256911921172) (lf 112709673787531)) (node (lf 97318390292645) (lf 684626310076760080) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 9372026940224896368670) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892515) (lf 1004393985764278284) (lf 1892515) (lf 1892515))) (node (node (lf 6493974569610265067656) (lf 3211569) (lf 8781478931584518651940) (lf 6493974569610265067656)) (node (lf 133602945179827) (lf 8855337954478412857360) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125265038) (lf 15033172008) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960235) (lf 1004410480049553444) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573028832560971784) (lf 3440993) (lf 8707908139066776682552) (lf 10330573028832560971784)) (node (lf 31339772813353) (lf 837756396002066460) (lf 31339772813353) (lf 31339772813353)) (node (lf 8117540287063797563540) (lf 105565196386356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695729) (lf 1099008066416705644) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 11208351879) (lf 16846315707) (lf 8707800028486463782924) (lf 11208351879)) (node (lf 810742502000967812) (lf 1597480) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 1135030259721961500) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 8855365009061525962828) (lf 16980386013) (lf 16980386013))) (node (node (lf 43431850270727) (lf 3178765) (lf 140748629737510) (lf 43431850270727)) (node (lf 11879669927) (lf 9663905808) (lf 11879669927) (lf 11879669927)) (node (lf 13758980235) (lf 12080021544) (lf 13758980235) (lf 13758980235)) (node (lf 7852564517) (lf 1004393985898496014) (lf 7852564517) (lf 7852564517))) (node (node (lf 1220629) (lf 3277117) (lf 8560081975002093977638) (lf 1220629)) (node (lf 7852171315) (lf 837753097467166744) (lf 7852171315) (lf 7852171315)) (node (lf 62128917192781) (lf 1144013272942362676) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 1099000915765919782) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7969822186296669536392) (lf 3260781) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717040857240) (lf 123151745089564) (lf 101717040857240) (lf 101717040857240)) (node (lf 1777863) (lf 7084387493895012302902) (lf 1777863) (lf 1777863)) (node (lf 141303419347177) (lf 7674512142180183867400) (lf 141303419347177) (lf 141303419347177))))) (node (node (node (node (lf 1204357) (lf 16443662515) (lf 8560036922513145774088) (lf 1204357)) (node (lf 10551960965571011592206) (lf 3416479) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362510365) (lf 927840484519739420) (lf 4362510365) (lf 4362510365)) (node (lf 15101272277) (lf 9372080996614564446262) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379382255801213173892) (lf 69827243729007) (lf 738678309751390228) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 1008913531397734458) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 918828892587393054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 139653010145376) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 26939175854089) (lf 3375389) (lf 1062963872007028816) (lf 26939175854089)) (node (lf 1450033) (lf 1080943082922639376) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 900825483422728232) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577798375) (lf 1004403881905946644) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283269) (lf 3375437) (lf 1153051258388316202) (lf 117110136283269)) (node (lf 134702322458773) (lf 6862999526919656341528) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 13691617356) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574799) (lf 1071979318672736304) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 2483101701) (lf 139104664330421) (lf 9002839845076273135624) (lf 2483101701)) (node (lf 123705863905425) (lf 13086556188) (lf 123705863905425) (lf 123705863905425)) (node (lf 2089153) (lf 927843783054671900) (lf 2089153) (lf 2089153)) (node (lf 1827037) (lf 138550948364346) (lf 1827037) (lf 1827037))) (node (node (lf 11476787339) (lf 141304358772929) (lf 1153014973027663892) (lf 11476787339)) (node (lf 1342104577679573002) (lf 13826023502) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 44535120437257) (lf 105563719991326) (lf 44535120437257) (lf 44535120437257)) (node (lf 876647) (lf 950373879711924232) (lf 876647) (lf 876647))) (node (node (lf 114908697059465) (lf 3162407) (lf 6789194542823244169252) (lf 114908697059465)) (node (lf 132504104607917) (lf 7084387473004291375120) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695823) (lf 1144026463994478632) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461640) (lf 129757338665068) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671546515) (lf 3359063) (lf 8707691962986127622194) (lf 10671546515)) (node (lf 12416639155) (lf 112160387203096) (lf 12416639155) (lf 12416639155)) (node (lf 1990867) (lf 6863008549512073887796) (lf 1990867) (lf 1990867)) (node (lf 17114718439) (lf 140752455139384) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 13221666949) (lf 8523849851) (lf 738678309214519308) (lf 13221666949)) (node (lf 1466531) (lf 878307491057238046) (lf 1466531) (lf 1466531)) (node (lf 12953526449) (lf 1144024264971190300) (lf 12953526449) (lf 12953526449)) (node (lf 6510321749) (lf 8855355999663247949896) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552868493) (lf 3293443) (lf 801730904363253796) (lf 112711552868493)) (node (lf 130303739125925) (lf 83572547584016) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 105564659515432) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990851) (lf 1004403881369075724) (lf 1990851) (lf 1990851))) (node (node (lf 7674638256168252833928) (lf 3162419) (lf 8560226089090658467876) (lf 7674638256168252833928)) (node (lf 102816619585683) (lf 8855355968876922372112) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 16912449576) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846282987) (lf 1071979317867429924) (lf 16846282987) (lf 16846282987))) (node (node (lf 101715631349911) (lf 3539297) (lf 8560226106682844512324) (lf 101715631349911)) (node (lf 31339772715033) (lf 954849988058529820) (lf 31339772715033) (lf 31339772715033)) (node (lf 729159) (lf 9298059832039456702516) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 5239505895649074839560) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1122313) (lf 8389615733) (lf 1153051256375050252) (lf 1122313)) (node (lf 8412526040113556504708) (lf 112161730093132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 17046683676) (lf 1613893) (lf 1613893)) (node (lf 1135030266232471756) (lf 123158993305676) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9961593089371192508422) (lf 3293453) (lf 882802294725836848) (lf 9961593089371192508422)) (node (lf 1450151) (lf 774706006990241808) (lf 1450151) (lf 1450151)) (node (lf 8634004080183119200394) (lf 927841584031383592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241477) (lf 950360685974847502) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004497941) (lf 3408193) (lf 8707691956389057855526) (lf 29139004497941)) (node (lf 7852204085) (lf 954846689523630104) (lf 7852204085) (lf 7852204085)) (node (lf 53331750363153) (lf 1135007173199233078) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091621) (lf 1004403883382341674) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080612379) (lf 3285391) (lf 2080612379) (lf 2080612379)) (node (lf 3959840811) (lf 139646432772124) (lf 3959840811) (lf 3959840811)) (node (lf 2023635) (lf 9297996782744185028662) (lf 2023635) (lf 2023635)) (node (lf 141303419347121) (lf 792721504474628104) (lf 141303419347121) (lf 141303419347121))))) (node (node (node (node (lf 1204359) (lf 9224480056519836713138) (lf 6789167505832317108232) (lf 1204359)) (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (node (lf 1423172670513905692) (lf 1135006070465789980) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 15101272217) (lf 8855301948771138011194) (lf 15101272217) (lf 15101272217))) (node (node (lf 900803498022609028) (lf 14093884496544902529118) (lf 828750302298963988) (lf 900803498022609028)) (node (lf 57727112241161) (lf 12482797626) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 1144008873956327454) (lf 5302198343) (lf 5302198343)) (node (lf 141302345441441) (lf 1004379691844468744) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 44531361882121) (lf 3359007) (lf 140753058922600) (lf 44531361882121)) (node (lf 62126769446929) (lf 819749699845537808) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510062301325) (lf 1008911876090232872) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911047) (lf 140752454844436) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087049461892) (lf 3359055) (lf 8560118009296671146032) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 7527091320773662916632) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085524113) (lf 13825835086) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503584177088541573198) (lf 1004410480989077554) (lf 13503584177088541573198) (lf 13503584177088541573198)))) (node (node (node (lf 4630618117) (lf 1135041812513849524) (lf 8707800026287440527368) (lf 4630618117)) (node (lf 1008894837821472912) (lf 107215269134364) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114292407) (lf 1135009369000722460) (lf 17114292407) (lf 17114292407)) (node (lf 1810587) (lf 112163071557696) (lf 1810587) (lf 1810587))) (node (node (lf 7453250302387237781643) (lf 141303419248833) (lf 9002812830075578630164) (lf 7453250302387237781643)) (node (lf 10994736881380117200906) (lf 16107724912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135164195684672269221896) (lf 8265060166213724373022) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892581) (lf 1062972116733624328) (lf 1892581) (lf 1892581))) (node (node (lf 97316510998665) (lf 3326247) (lf 6789203550022498926628) (lf 97316510998665)) (node (lf 1466419) (lf 8265006115321614434320) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 13825065000) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957033582792) (lf 17181179999) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 6715326495144419672198) (lf 3539287) (lf 8707800049377184710706) (lf 6715326495144419672198)) (node (lf 12416639143) (lf 116558433779736) (lf 12416639143) (lf 12416639143)) (node (lf 64327135043605) (lf 9371765743541136310324) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1062972121565462608) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1006706695) (lf 8523833403) (lf 936836692819181580) (lf 1006706695)) (node (lf 10773132748219717271556) (lf 1144021518340046878) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17248559281) (lf 1135019264605519900) (lf 17248559281) (lf 17248559281)) (node (lf 6241820749) (lf 8265096218100487585864) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 1044925284241702948) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 810727101253779472) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 1409064) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726437) (lf 1062972117002059788) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422724115) (lf 3424567) (lf 8707908128071660404772) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 116557896908816) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843434569) (lf 837768498280611892) (lf 62127843434569) (lf 62127843434569)) (node (lf 15772246187) (lf 1004399485067329574) (lf 15772246187) (lf 15772246187))) (node (node (lf 119307817394325) (lf 3342691) (lf 1153052360450097232) (lf 119307817394325)) (node (lf 35737953443865) (lf 98959536488476) (lf 35737953443865) (lf 35737953443865)) (node (lf 679959) (lf 9298086853637220974644) (lf 679959) (lf 679959)) (node (lf 141303419363565) (lf 7674476113383164837896) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 40134926082057) (lf 141304224768245) (lf 140748226936846) (lf 40134926082057)) (node (lf 10847144904496058220550) (lf 1409187) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115941660810297348) (lf 864777994169024542) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1040479) (lf 116562057658446) (lf 1040479) (lf 1040479))) (node (node (lf 9731956871) (lf 3440913) (lf 1098975076840013872) (lf 9731956871)) (node (lf 16040468623) (lf 7084261372214724771856) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162629) (lf 1135007169977434152) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676901) (lf 1044957718626762766) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190509573) (lf 3522881) (lf 1153035864956862502) (lf 46731190509573)) (node (lf 7852171301) (lf 711652306692849688) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573325) (lf 1008908582655885370) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057627309) (lf 1062972119015325738) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671579283) (lf 3506545) (lf 10671579283) (lf 10671579283)) (node (lf 12550824107) (lf 109962706092060) (lf 12550824107) (lf 12550824107)) (node (lf 1826967) (lf 8265042165009354391606) (lf 1826967) (lf 1826967)) (node (lf 9445818464107210014928) (lf 1062937482117349384) (lf 9445818464107210014928) (lf 9445818464107210014928)))))) (node (node (node (node (node (lf 548869) (lf 9445818463007429755056) (lf 7674584199774221926408) (lf 548869)) (node (lf 837756402512576650) (lf 3309941) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126002723126591642) (lf 131952938975260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777753) (lf 116560447045686) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605869320014209028) (lf 9445872513900345131228) (lf 8707691943194918322190) (lf 79791760605869320014209028)) (node (lf 15503515783) (lf 12214255651) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 1008893184392364062) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826975) (lf 139651802185806) (lf 1826975) (lf 1826975))) (node (node (lf 13892706439) (lf 3227925) (lf 1044936279357980728) (lf 13892706439)) (node (lf 1958059) (lf 837748699420753936) (lf 1958059) (lf 1958059)) (node (lf 100344827939109294114947140) (lf 927843783054671912) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 116009215361044) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237060) (lf 3260741) (lf 1153018273038991402) (lf 83418980840616371656237060)) (node (lf 134702591025331) (lf 1008889885857480728) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912858284177) (lf 12886310976) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167084) (lf 950360688256548912) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 1597579) (lf 112434676543674628493180980) (lf 1153018270757289992) (lf 1597579)) (node (lf 88521357598865) (lf 79167521841168) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581243) (lf 954863182198259740) (lf 1581243) (lf 1581243)) (node (lf 680011) (lf 9298077849736501100602) (lf 680011) (lf 680011))) (node (node (lf 2885902347) (lf 17114783983) (lf 140748226986004) (lf 2885902347)) (node (lf 57728185999397) (lf 12886237248) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 7527091324072197799966) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005126304) (lf 1004393985495842824) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10035389090457605750792) (lf 3522847) (lf 6789149506826970382372) (lf 10035389090457605750792)) (node (lf 11216124835161333628944) (lf 1135001673762045968) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 130306960629901) (lf 927851479636181032) (lf 130306960629901) (lf 130306960629901)) (node (lf 1908841) (lf 122607358967856) (lf 1908841) (lf 1908841))) (node (node (lf 2080563219) (lf 3539279) (lf 8707800048277673082928) (lf 2080563219)) (node (lf 65424767508531) (lf 7379562404179991855128) (lf 65424767508531) (lf 65424767508531)) (node (lf 8855378520966094717072) (lf 15033794656) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194343) (lf 1004410481391730744) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 10000343173) (lf 8523800631) (lf 8781695088973470040072) (lf 10000343173)) (node (lf 303139) (lf 1597468) (lf 303139) (lf 303139)) (node (lf 2089143) (lf 1080969471201902620) (lf 2089143) (lf 2089143)) (node (lf 2056403) (lf 123158187999296) (lf 2056403) (lf 2056403))) (node (node (lf 9887797105876965343236) (lf 1157564758318907584) (lf 9002893894868871446548) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 16913031292) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035271) (lf 116558836432926) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925351) (lf 1004384090159480844) (lf 1925351) (lf 1925351))) (node (node (lf 114909770817673) (lf 3309867) (lf 7674674287159932289060) (lf 114909770817673)) (node (lf 92487031319405306755432466) (lf 7527172381168909221904) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297862) (lf 1135023662652096552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960523) (lf 950357388916310052) (lf 7449960523) (lf 7449960523))) (node (node (lf 10330573028832560988180) (lf 3318163) (lf 8707800052675719594040) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 86864103194652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 7600923348458071916596) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913457) (lf 1099005867393450088) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 10134560903) (lf 17114816755) (lf 7674611223571009454092) (lf 10134560903)) (node (lf 99517413499013) (lf 327715) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197630113) (lf 14227767324) (lf 141300197630113) (lf 141300197630113)) (node (lf 8389369885) (lf 138551887888456) (lf 8389369885) (lf 8389369885))) (node (node (lf 17043571204107) (lf 3227913) (lf 828753601639153702) (lf 17043571204107)) (node (lf 1062946280693907596) (lf 927820693310242832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302231115) (lf 918833285130780712) (lf 5302231115) (lf 5302231115)) (node (lf 7315693637) (lf 1004384090293698574) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013723795) (lf 3178813) (lf 1153052357497307172) (lf 12013723795)) (node (lf 3825639475) (lf 139647641436176) (lf 3825639475) (lf 3825639475)) (node (lf 53331750395977) (lf 1080962878159061044) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148749317144652) (lf 1044957720237375526) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 6789122479188201341064) (lf 3178861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288703129) (lf 112155286634524) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038938879508502) (lf 131953475846196) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363537) (lf 7674485120582419595272) (lf 141303419363537) (lf 141303419363537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8255332403) (lf 6494001586253917896712) (lf 77978150488493595035746308)) (node (lf 1946329101) (lf 3187075) (lf 1946329101) (lf 1946329101)) (node (lf 3959857181) (lf 837768490630152220) (lf 3959857181) (lf 3959857181)) (node (lf 6510288969) (lf 131953610063926) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432581) (lf 1139548161054703836) (lf 1153035863346249742) (lf 84122371432581)) (node (lf 22542605918217) (lf 878307492936286266) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 1144001175226744862) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517712) (lf 139652204838996) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9346855575561) (lf 3408153) (lf 1062957274937262148) (lf 9346855575561)) (node (lf 16040386703) (lf 927820693310341136) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114897932) (lf 12482723880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927719) (lf 1004396185324437524) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190661) (lf 3408201) (lf 1153029268155433002) (lf 99516071190661)) (node (lf 101716973625493) (lf 819749700382408728) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 1144024268058640456) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 1004417077924724784) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1089541) (lf 134706483601589) (lf 8560117987306438590472) (lf 1089541)) (node (lf 123705863954577) (lf 107213927677976) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953510047) (lf 864793387331960860) (lf 12953510047) (lf 12953510047)) (node (lf 614427) (lf 9298167921729048674362) (lf 614427) (lf 614427))) (node (node (lf 11476770955) (lf 141304359002305) (lf 9002749779680795328532) (lf 11476770955)) (node (lf 57727649128457) (lf 954873085252239432) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 7084387480700872769566) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 950360685572194312) (lf 942181) (lf 942181))) (node (node (lf 97316511015053) (lf 3260709) (lf 8781397866791225835556) (lf 97316511015053)) (node (lf 12953460881) (lf 98965710602256) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898132620) (lf 1008918473160097832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282128667113555558440) (lf 122609506451536) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671562903) (lf 3473749) (lf 1153049059767681072) (lf 10671562903)) (node (lf 93696104703966975552176150) (lf 8265042148516679974936) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 16912842876) (lf 696403) (lf 696403)) (node (lf 17114718443) (lf 1062972119954849848) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 11074117765) (lf 16577781943) (lf 7674485122781442850828) (lf 11074117765)) (node (lf 1351843) (lf 107213927727134) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1008916274136809500) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 9372081002112122585152) (lf 2056347) (lf 2056347))) (node (node (lf 112711552835723) (lf 3227907) (lf 1153052356423565332) (lf 112711552835723)) (node (lf 97318390292621) (lf 5829855753602429288464) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 138549069316126) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990891) (lf 1004396184787566604) (lf 1990891) (lf 1990891))) (node (node (lf 7674638247921714299016) (lf 3244337) (lf 9002839860469435924516) (lf 7674638247921714299016)) (node (lf 102816485367955) (lf 109960827043856) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092016033906830) (lf 1135030259721961512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846266603) (lf 1004417077119418404) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520954929301) (lf 3473761) (lf 8781695115361749106744) (lf 88520954929301)) (node (lf 31339772813337) (lf 864777994168942620) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 9298023803242437673012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 140753327874156) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 11208417415) (lf 16846250171) (lf 8781587004781436207116) (lf 11208417415)) (node (lf 1026919682631049378) (lf 138546787147816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 1144037459110920220) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 113263388508236) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789811215) (lf 3195149) (lf 882798996190953514) (lf 43432789811215)) (node (lf 1450155) (lf 1134986279256293392) (lf 1450155) (lf 1450155)) (node (lf 15772278987) (lf 1135006070465789992) (lf 15772278987) (lf 15772278987)) (node (lf 6778560549) (lf 1004396184921784334) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944596496403) (lf 3326269) (lf 1153018272770555942) (lf 15944596496403)) (node (lf 64324987412517) (lf 864774695634042904) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 918834391085056054) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057873069) (lf 140752454991910) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7969822190145161576584) (lf 3309933) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105565532897432) (lf 131948911853596) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023641) (lf 7527109351664846848054) (lf 2023641) (lf 2023641)) (node (lf 132507057856721) (lf 1153002877594271752) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 1335429) (lf 16846348531) (lf 8707610875103090622472) (lf 1335429)) (node (lf 1288081172555055126) (lf 3506557) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 8389140533) (lf 1008905279020367900) (lf 8389140533) (lf 8389140533)) (node (lf 14564368585) (lf 7379562422871689527354) (lf 14564368585) (lf 14564368585))) (node (node (lf 900799099506311300) (lf 1720444884832141406) (lf 747685509006147604) (lf 900799099506311300)) (node (lf 57727649128487) (lf 1080971125435793466) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 1080958479173025822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345474257) (lf 138554572243056) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 44531361898505) (lf 3391773) (lf 140751448309840) (lf 44531361898505)) (node (lf 35737416572945) (lf 9664004112) (lf 35737416572945) (lf 35737416572945)) (node (lf 130305886871693) (lf 918839882200645672) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257863) (lf 1004410478975811604) (lf 15638257863) (lf 15638257863))) (node (node (lf 810731505810817156) (lf 3391821) (lf 1153052357899960362) (lf 810731505810817156)) (node (lf 828761849185206420) (lf 7084360455804573614104) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085556881) (lf 1135019267827138636) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438291535) (lf 1099000916437008432) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 4630585349) (lf 134705544077493) (lf 1153022668803866632) (lf 4630585349)) (node (lf 123708011454617) (lf 13087637532) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341535) (lf 1008908577555300380) (lf 17114341535) (lf 17114341535)) (node (lf 1810643) (lf 139650460008506) (lf 1810643) (lf 1810643))) (node (node (lf 13624270987) (lf 141304224686305) (lf 1153018271562596372) (lf 13624270987)) (node (lf 1342130966965346338) (lf 14228676692) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 57730333745221) (lf 9298023791147809767454) (lf 57730333745221) (lf 57730333745221)) (node (lf 942183) (lf 936823495659749384) (lf 942183) (lf 942183))) (node (node (lf 97317584773263) (lf 3211559) (lf 7674638258362913259556) (lf 97317584773263)) (node (lf 132503030833297) (lf 102264245534736) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523139655) (lf 954876376337989672) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957033582820) (lf 130856850292846) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12282159251) (lf 3408215) (lf 8781478939281100046386) (lf 12282159251)) (node (lf 101717107957927) (lf 8265069170114444247064) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 8264961099116549947444) (lf 1728659) (lf 1728659)) (node (lf 16040911055) (lf 1062972120760156228) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13221798021) (lf 8389615675) (lf 747685508469276684) (lf 13221798021)) (node (lf 1351717) (lf 10940039198) (lf 1351717) (lf 1351717)) (node (lf 12953526433) (lf 954875276826345500) (lf 12953526433) (lf 12953526433)) (node (lf 6510321741) (lf 112163608428616) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552835717) (lf 3318163) (lf 828752502127525924) (lf 112711552835717)) (node (lf 130303739125901) (lf 711647907975233552) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 112161729380392) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990819) (lf 1004410478438940684) (lf 1990819) (lf 1990819))) (node (node (lf 1204243) (lf 3195187) (lf 8707800041680603316260) (lf 1204243)) (node (lf 133602945163411) (lf 112159850332176) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843434573) (lf 17046683688) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943819) (lf 1099000915631702052) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462601) (lf 3162467) (lf 1153035866970128452) (lf 101715094462601)) (node (lf 35737953542185) (lf 1008893184392282140) (lf 35737953542185) (lf 35737953542185)) (node (lf 974937) (lf 112162266251316) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 720652915320127496) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 22541666230281) (lf 8389566573) (lf 1044923084010487822) (lf 22541666230281)) (node (lf 1368103) (lf 112163273670732) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 1144052852273938460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 131955086458956) (lf 1826911) (lf 1826911))) (node (node (lf 87420906365067) (lf 3211535) (lf 936845490254381104) (lf 87420906365067)) (node (lf 16040468647) (lf 6641539514444890226704) (lf 16040468647) (lf 16040468647)) (node (lf 1679437) (lf 954863182198259752) (lf 1679437) (lf 1679437)) (node (lf 15638241445) (lf 1004403881503293454) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190542357) (lf 3440961) (lf 8781478932684030279718) (lf 46731190542357)) (node (lf 31339638464533) (lf 10200776728) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 900822191598796858) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 1004410480452206634) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3959660571) (lf 3342703) (lf 3959660571) (lf 3959660571)) (node (lf 3959775259) (lf 98967589650460) (lf 3959775259) (lf 3959775259)) (node (lf 1728663) (lf 9371783759039157452854) (lf 1728663) (lf 1728663)) (node (lf 141303419314385) (lf 828750301493657608) (lf 141303419314385) (lf 141303419314385))))) (node (node (node (node (lf 1335431) (lf 2007157) (lf 7674611221371986198536) (lf 1335431)) (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (node (lf 1423205656265441332) (lf 1144013269854748700) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 14564270233) (lf 105565599039546) (lf 14564270233) (lf 14564270233))) (node (node (lf 1138699) (lf 141304358953199) (lf 1044923084413141012) (lf 1138699)) (node (lf 31339370061861) (lf 13087752250) (lf 31339370061861) (lf 31339370061861)) (node (lf 6912811079) (lf 7084360459103108497438) (lf 6912811079) (lf 6912811079)) (node (lf 141302345375905) (lf 1004380791356112904) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 44533509398541) (lf 3408159) (lf 140753327358060) (lf 44533509398541)) (node (lf 1369129474381381648) (lf 837764098355052560) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 130306155323533) (lf 1080969471201902632) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 116009483894820) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087250813060) (lf 3408207) (lf 1153022671488221232) (lf 954862087250813060)) (node (lf 1098979476296204436) (lf 100065759117336) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 132505178546321) (lf 1135020367338766414) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735787) (lf 1044957721042681906) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 2483200005) (lf 1103514964915290292) (lf 8781587002582412951560) (lf 2483200005)) (node (lf 1008911880453079192) (lf 116561319460892) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1532063) (lf 1144016568389681180) (lf 1532063) (lf 1532063)) (node (lf 1827019) (lf 8265069192104676802624) (lf 1827019) (lf 1827019))) (node (node (lf 1155085) (lf 1157564759124345056) (lf 1153019371074240532) (lf 1155085)) (node (lf 12550774955) (lf 1135039055815114787) (lf 12550774955) (lf 12550774955)) (node (lf 99135754527527676485877768) (lf 112160789856286) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925349) (lf 1071979315988381704) (lf 1925349) (lf 1925349))) (node (node (lf 114908697043081) (lf 3162411) (lf 7674647265562168016932) (lf 114908697043081)) (node (lf 32439284441139) (lf 8855301925681393827856) (lf 32439284441139) (lf 32439284441139)) (node (lf 100948774286038799349235726) (lf 1135020364117164072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957033566408) (lf 17181696160) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1253401) (lf 3359067) (lf 1153055656971763762) (lf 1253401)) (node (lf 12282388647) (lf 123155503644696) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726248130400632900) (lf 7084387492795500675124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 1071979320820219984) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2617319431) (lf 17114833147) (lf 1044923083876270092) (lf 2617319431)) (node (lf 10773348927599102173218) (lf 107214597963816) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17248559265) (lf 1008919572671741980) (lf 17248559265) (lf 17248559265)) (node (lf 8389369941) (lf 116561655005256) (lf 8389369941) (lf 8389369941))) (node (node (lf 918828891648401546) (lf 3547567) (lf 1062939682751217700) (lf 918828891648401546)) (node (lf 130303739076749) (lf 819734300642738192) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 138550008840232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852597349) (lf 1071979316256817164) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422773267) (lf 3506487) (lf 8781695104366632828964) (lf 3422773267)) (node (lf 8929043885775664726162) (lf 8855446040869469945872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 900818893063913524) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224444023324234301610) (lf 1004400584578973734) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715094446217) (lf 3178857) (lf 1153051262549065832) (lf 101715094446217)) (node (lf 11511056563710483300376) (lf 100059182333980) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 778263) (lf 116560312827956) (lf 778263) (lf 778263)) (node (lf 132507192107217) (lf 1152998479547695112) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 79790579942186610048679940) (lf 139105067245805) (lf 1153011674090078222) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 1597612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 900806791724859422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778271) (lf 8855446074954330406990) (lf 778271) (lf 778271))) (node (node (lf 10671497359) (lf 3457297) (lf 140749300826160) (lf 10671497359)) (node (lf 1400999) (lf 8264852992934283558928) (lf 1400999) (lf 1400999)) (node (lf 44535388872717) (lf 1144014369366392872) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 1062972117136277518) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801187861) (lf 3547567) (lf 8707908129171172032550) (lf 46732801187861)) (node (lf 7852171285) (lf 86871619387416) (lf 7852171285) (lf 7852171285)) (node (lf 132505178595533) (lf 1080966176693944378) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590605) (lf 1071979318270083114) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671579275) (lf 3178869) (lf 10671579275) (lf 10671579275)) (node (lf 12550824091) (lf 112161729380380) (lf 12550824091) (lf 12550824091)) (node (lf 2023623) (lf 109963377180726) (lf 2023623) (lf 2023623)) (node (lf 9445818464107210014896) (lf 140748226887688) (lf 9445818464107210014896) (lf 9445818464107210014896)))))))
set_option maxRecDepth 524288 in
private def p36121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f9a939c5d30ca619c4334868f1d2526062718fed09ee260481c846b008211fa4c0c4fb04d6138c7f68eb508de015c38184970cde173c30a9273130240f2939c7bd0f7e410c81f845d1146231a4efc5b90b7a40e44b4c46f00ae1c0c24b490589f609ac36f84e31fda277c4f088cb119a24d4482896913d2280441488230b7216f435c903908de015c381849909ee26043b4903c930314947ee820f0846083c01c902d05361c2c12483d30302002c13e4883a026138c7f684fb04d640b4931903908d61bac02085bd110640ec385829b24e620a4439927b126a232c4c089df08fe1cac27b87bd0ec61e2c81e527ba05a0a6c3859279849209ea93ac8d7121549ce14d870b049227fc465893504f5220e27184fb24c6093c37b8271009e220c938cfdd1fda083c9399038910713ec931903909c63fb42de86f724e240ac127826f04e2013c7ee820f24ea410c00986eb103e3ad4441901f014649b427b92778f121b1c39b4c27941e24fa441c7530f0e0b2c44183490ba6309a93acfdd20721fc4939d03d0a5a140c5ff52718492138c7f684fb04d640b40ae880d07460d144aa88cb13fe498c81c86eb0b7a2092937c7f90e79138e27d824f00a6138c81e92598dfa09c24abca1112ad138e02984fb04d640b4127925906ca0e241ca902b208221dc40686e504e21bdc81d882313fe232c49a895509c6499e17a901289c7093414d83a309c5496602984fb18db093c136453382823fe2271c4e300160d12296c5330c7214b227dc24f05b60b64166903d1fba407c933925920721c0c27d827293df187c27044fba4b240e438182db207a0b647ee82cd203e499c051874506ca49bc7f6927120560e2c82086e5208221dc7f68039041e028c3a2824b1d6e3acc75a9273119624fc15d83f907ee13ec282c769019227bc4e388f489f7083c23784f70a0a13ec24a84990c66185c4df85cf11c219c433489c90d2631b2939c039041e11bc47689ff019213dc24c85b9105149c601c820f08de028c12583f502ba0aec49f88cb11da240c064818509ee16e424c526f86ca1d141258389072a40ac82083f50dca21dc40682bb127e232c4ff8822a4b30b647ee82cd203e028c16d903d0e8a092c3738503007a4964936902b07ea0aec49f88cb11da279c0648769041e21dc7f68395208149b601e846b07120e2c7f69041041e16f4064847f11e249a65058984a4b30b647ee803d05b640f428186e708d60b3480f926701461d14125824f04e61b04380904110ee1da44f389eb1196234449f8985057611fc1f983f50b7a40ac92c8feca4cf028c3a2824b049e0054017805704ce014c81c8fed08d61b9c281820f019223b447888cb11a224fc4c282bb08fe0fcc1fa85bd20564104932c81506c109ae12792632072499c017804f00a63f747f6826b04de0d941c1839120564104126815d101a16f4107818524ca240a135c0531fda013c7ee802f002a11ac12786c10db61bdc37e870104d640ec81e90410a0616f423f8981130a232c468893513ae23c4934926ba03e028c10780c8a4d30bcc17882ed207e3f9c80987430e12018412486bb050220341d0835f2055499e9319039049e09b41388365071e0e0c1c886db0dfa3fb48159041207a05742de824d101a21dc41389ff24cb232c4aa834707ea0bbc80f5263849e015c3818270a4c327ac92fca0b12594976374803f04c9496e3ae80bb059549660b28360a4af404c14b8cd6a4ab23b44c080c902fe11fa929cfdd062a3f9c0a7811116411e3633486150d451e2e3c586bf0f194946125806104f9493e47d924d94362472925c7130e69492640a838b107d2d661c383b507d52d46803837b1fd92d265a4924916a215a42a98b589693492c5a88b4d0aae2d22925d24b1caa156472d524b8ae2159472852498aee15ac2af8e6c96a32d445aa855d168d491e02f870b04f9491666e87291b1949069208cba932727ec4c952438d02186c2ce86a2a483322c3948cca8e7f1fdc39ec73f0d7a1cf291fc6810b621854302523d852e0a2c804523b8d0215f42748548a4731a0c90b51238492091c1259122a46f02bc16780d8899f133c26186049f173e347c58604a45f48bc3dd48178c0a194440b86d910d2214291ac40710df21bc43686d8a46707fc01644e38e1609fa26ec4e30bda1372918c46f0b921bfc24c522f8eae1d54328522d8c3e07b2915c61f03dd48a64e59227942a26aa912c6610b8208444d69223941a2462910c65b04221a3c90fc917142a272a90ec4e70a112696278854e914b1a1430288a50ca1237646e89a48bbf17942ef8896a4371a0c25084e90af6152290cc6810b06485e250854ca42b128434085830a91484e340858f0cd61a82908c865111d483e2748528a41b403c810829b2049482e0e59209923a286c48652078cfe07ec42e8219240b225c0f8c92513a6288a0f3c1f10be2079a901c7450ec9480638487490f3547fe37987348ee31dc43bf86d8a3fb0c742b880c3024947ee33f81f523dd47e63b987810db147de5418a810db147d61f481eaa3e719e430486550d2147c68f991f11bf20f3c6e651f397562e7c1e58b98a3e30f641e98db8a3df06ac10b51ed8cae15bc28451eba07e40f43e19022a3d319e42bc86110d291a36308868c816302b40588650a3cf05941af51e5848e09828f1c04d01b5) (ReplayFast.packedGroup 6 0x27d450252498a0600f423588770dca083c2de842308fe49a44b54cdf8b76498c66a805324e12cb65829041207a1b942dd826b05660b9c9318b2c8b7709ac8118451160a410427d824f009e335416982df203e40f4125887719a609cc2dd8fed071240ac66bc3f509c612c6258841e8b7709ac8118451009e335416f8b05208240f443b8cd30dca0b4c80f8745049602fc75b8eb319ae16e42de85bb207211bc24c84f70ed2279c4f488cb119a24fc4a684e305720fdc1fc80a9014a18cc7f389bf11c223ec0918325062247aa66bc26b204611440278cd505be2c14820903d10ee334c37282d3203e1d1427d8cd7055a0a4c81d901319be33be3b289eb10532344501882899bf1c643de873699af2c14820903d10ee1b943a2826b20464a4c66b4cdb89ee036a66bc7650642495c4f44cd3a07a13ec13590230dee09a481d87cd055a33ac6718cd319dd3356135902308a22c14820824f04e21bdc37e903b207a1f34156887719b6335466f8cd39172201a596d0391fba408c81e852d0a062cb466b925323d60a4c1879012965b1d1412592a4960b492466982d31fba0b5481e84fb04d6408c582929d207214b428183051fce053c0888b2c960b3f74135902307220e2c816902b08a20c1417f8fe7029e404c088829307462c142168b08a4af28444a64cd3a4921c0427d826b2046093c931826f04e20e541c8838b002600bc0278fed205a40ac7ee820f08a2334c92acfdd207209ac811824f07e60b2c3a98305207a14b494c4cd3849a057420e896712d6232c4688955120e49b40c083d519a6109c66a52498e0213ec1359023049e407c125924904de09c41ca83910716013c7f6902d20563f7422883f51215492680f824b0e0213ec1359023049e492481e92950e8a0b9c92a804f09c609cc49f8943072a0e441c588cb11a23fb4816902b1296279c4ac815d08a20c949368347064204341d083a30d5e0ab48098767207613dc38c80db00360a2292ad01f0e0209ac12783f505ce40ac027838b04e5492680f8701049e49241f983f520560e2c932801504e5492616f8fdd203e092c27d826b204649241ca83911fda40b4228890aa4930b7c7ee901f04961c0427d826b2046093c13980531fda242c924844f08a23384816843907d1492616f8fdd00a63fb4107802f0146092c27d826b2046138c485893f062e232c47680c489f7093c1b2929709f60fcc92b925504e6005495390412492499416a902b07ea407a953c365049e49541398053254d495694b84fb049e1bf438092552082407c1fa8375255240aa952c0a30a064a9292bc365049e09bc37e9256a55340b41f98365076a0d741ad881502ca4104953c37f1fd94a963b389e7119624fc15c52a3a07e4a861888fe6a53f23644f8529b941e24d294bc24b203e0d9412792550dfa0b541375255a492495c94b904089f70d9412792550dfa09cc0298fed06fe0dac82084fb205549561b2929d207211ac127903d24924104372929b24ae4a5c80f929f04e600bc02780531fba3fb4051850324aa309c15d529fa492410492b9297203e40f4372826b20461bdc81d87cd10ee480c4f388cb127e138a94ec24f00ae1c0c1395257a07a0d941359023049e498c137826d20721bdc027903b1fba14b43e685031b26494c92b830f10014a6e9249041207a0d941359023049e1d0c3a2903f203e4a5c931826d2072013c7ee852d06124a662819252a52f0d94127836d06fe40ac7f6805302ca09cc36082bf06c1492681e836504d6093c380826f04e60054017804f00ae014c7ee90391fda4a549248745203e0dac81582bf24c94a5681e902325271ef43e691eb20764a463898736a49340f4373850308d61c043b389eb11a2261423f85b906d64924815528f84fa01847f3528d8fba410a945c8d112712776943874512921aec46c89dca513076c7fc52878e8a0ada942c7850e9f1d3c3a88650a5070c84940c935141e252a93fc815107513ee40a883b1102410a271c3a9056e3f743a282df20790ea605182b484d713ec135902d09c63fb41b983a8a4fb24dc939ca1112810ea617a83a8a4db05741a049818e02235e12788d69217083c051841d056a12c661389668753404c12484e31fda13ec135902d096240f4177901f075200bc02780571fba40e4296820f01461b9c2818d6124da032481588ed02ba0e8c1fa88cb12aa0d021d4c3a920821c0427d8905849e09c246bc04f04e1220e3fa90428963404c1d4904120861c0412484fb04d640b412787f511021e1c3a0874d0ea640fc80f870f05f23f9c052806105722504466893705020e8c137838b20550ea6809824909c63fb427d824f11060ea481d86f724c609c4017804f1fba49c410787f12086117419d810d05de0bec80f903f0e92028c06282b90757309c47643a989f609ac81682490e160a6c1d4887310ee40f482186fd0fea1e1c3a08753203e0be47f380a524a224dc466894105710ea627d826b205a0a6c38586df09c63fb4482872f095e277c41489ff119624d427d826b205a1b7c2718fed05361c2c482872f095e277c4148a0711ae242c50288d3130e280c468896b0e560eac1d4881f130212dc2589038896f11bc02b8703092912c62718fed095e277c40f8eb71d663ad423a84b70962179c4da88e1139249cc27d826b205a0a6c6a2527b85f2)) (q (ReplayFast.packedGroup 6 0x4104211826b002a00bc0278fdd00ae40e40298fed02b221dc81e85bd041e13ec127826f05aa407c1258187205605741fa8185068e240c271ca0f12a9061e2119043205a11641da83e882b316f4375820f205a13ec1278eb71d66056421083f302b620a40ae902b07060ed41ad415b849e2024406902b07060ed41af41598b7a1bac235896b11a2241c4c28a03030a061c23e847f104e05640ad86130a0213e44058633138a0d160e5826d91be244a135d043160a4104271903d10ee1b943598fed084640b427d826b2046093c13686b9101a40ac1c1929d04e640e437b85bd20761f34677426d960a4104271903d10ee1b943598fed084640b427d826b2046093c1a2902b07064a74136827320721bdc2de804124ae40ec41385030f9a280c7ee88d105a627ac901901e868b138c1a28b05208240f443b86e50d663fb427d826b204609340ae872f119625541a383f5203e222437b8703207640e43e6846b0e962246183903e911313ec3598fed02ba093439788cb12aa0d1c1fa901f160a4104271903d10ee1b94127827105a63f741078039105216e42de903908de1264339888f10f3192c2974829904e061493a8a068e5f2c1482084e3207a21dc37286b31fda13ec4f389ff104e16e42de903908de1c0c24c84f72495138e3598fed084640b4582904109f6093c37e827104e60b541c1901f2056092c1fa880d02ba0d1c27186df92b2282c4a143458d663fb4211902d160a410427d826b204640f43728877068a20a481d87cd0dbe2b046d58abf15860e0c134902b101a05743a5903f0e5e255446589e713fe1dac3e9c82709ee1f4a397c4fb068e0fd4397474b8e861c243a54829868a2c14820903d10ee1b94211902d04d6093c37b82730e6e0e0c3838713205640fc8f5824d101a1d0c560874b8eca1aec4f38a0f13ad0d165829041207a21dc37286b31fda108c81684fb049e1ef43a5903b0dee1f8c1388273207e0e0c3a1902b0eca0934406815d13ce27ac46588d112aa241c1a3834507ea0e8480f82d308b23f741f7820f007206fc0c0474b960a410481e8877084640b4135872710021b7c1c1902b160a410440688770dca09ac811824d060e0c3480f901307ea0a5c3858a6f13b91cbe183901e8dbf13ec6f446b3884640b4582904109f609ac127838f04e61bdc37e903b207a21dc35988071bd2108c816838f11724a241f846b3a07a09ac81187cd084640b41c784fb1bcd16ee444863b1121108e582904109f609ac81184510b763f7459686fd0e5e1ab435786b30dbe1bac81d903900ae498c94e82d5203e028c15c893f1286232c46888ed1206259c4ac84231fda0e2481583f50686410c1d187ed1199108e7ee80a30dfa410427d826b204605b41078039084603140648873021a044427b90431ff23f9c3a587ed0f091cbe59684fb04d6408c821872f10f240ec3f68eb504d6408c27d8b0520821cbc0298fed00ae40e42de8879207616ec7ee820f105221cc59686fd11b60a4c466c8cd2025236e029805711b6099c5ee48db99b21e2c33785d290f30ab4676826719b91cbe582904120862cb437e85bb1fba09ac811845109f6093c66a827305aa407c125872f071240ac40683f509c624fc4a188cb11a2252c4ac83430746404c43c88cd20760ab418f811111a70c2c7f348cd8e321cda397c5bb1fba2cb466a82d5203e028c12586fd160a4104414904310e609ac811845109f63fb4107803912160fdc39782b9127e232c47689031296032406284f7021a04447fc8fe70e961e1443cc7bd0fda0c84156903a8e973f747f68039041e13ec368874b0fa716e42de849920711d2e110845f030e06fc11d472f8b763f747f68039041e028c58290411052410c43c887510e62cb437e876109f63adc75986b50d721d043a4874b207e18cc3ee88a3137e27043c288e111b613dc4fc8a1d0192226447788f1119a23444f08a03104a09ac81189df095e3a643e982ad0e5d20a659686fd0b763f74135902308a22c1482084fb049e335c4148cd504e60b541c4901f1fda092c051820f0072108c4b3896b12da232c46888d3127e280c47982b901921ae427b88270b7216f481c8cdf88de1262414c5bb1fba09ac8118451160a410427d805700a640e47f6820f0b7a20a266bcb2d0dfa0f24582824f2056335c66a826f00a60e6a66bc24d165a09ac811845109f60b5466b901e99a701c43024b2da4924a7402b846f04d6408c2288b05208240f443b8cdf19a61b942dd8fdd09f62cb480f926d09ee12642dc9271071240ac40688271402280c46688d1129a25ac21180c3064a0c1c8f552718b72410443b86e51fda083c414c423105225aa936d249253a09ac8118451160a410481e887719be334c37285bb1fba13ec938902b07123fb4107842312da234c4f6926ca4e309ac8118451160a410481e887719be334c37284fb101a492c4f588d11406208a925cb05208240f443b86e504d649b4811524984d6408c2288b05208240f443b8cdf19a61b942dd8fdd207211ac01e850324e211ec257924911a627b43b587bd0f9a47ac925903aa49340e42dd8fdd207a2c1482086e504d6408c228887719be334c27d92491fda093c0298273071240ac4068a05104549c65829041207a21dc372826b2046261446889eb24db4a4c3b5525788d611fc413898724a7) (q (ReplayFast.packedGroup 6 0x41041ad81651fda0e0412386ed007e099449789f5121205a40ab83b707d6083c0df8fdd0772060a27ccce319c2102c5ee44cf809a065a1ddc46320850ede0b3825502b2401c123835d06b620540ab816520823fb4376803f0702099449789f5121206040df83ea82cf0e1c82083851fda01c412a878702ce0edc1da8362876f056480382470dda0d9401f8265125a282c4f58023002a3fe40a0923701b2036c80f82dd076d0ee601580150046056480382470dda00fc132892d141627ac75a8eb90b7216f481c83bb203e0ee437d903d1ff221dc3a2814119b61da21ddc2cf11e6496c35f875b0932148c32843b98b7a40e42dc802b002a056480386ed093213e41dbc4f7207a21dc164c7450ed1059e3c38159200e091c1c390410dda0d941c28fed007e099449889c7131224bc4fa8909125a282c47889eb00e2095475a8eb91fba083c4e29013130a0a4481d83b705920d8c00a802b02ae059c0c285b90b7a40e41dc86f5092e133c38a86d887731afc46484f709310b260ac9007070e410437683851fda00fc75a8eb907720eec39e84af099e0b224e2c2f500e126161c28fed02b2401c123838720821bb41b2803f04ca24a4507893500e226144e2870f05e640fa4e2c159200e091c178928e930b3f7449f893502b2401c123901f01460ae435a925124f523263a08159200e1bb406480a3203e1d4c46448f3859e0b2a414c7bf13c509ee0ac90070dda1ef43f487f504f51f9643b87648f0f01c41b283851fda0e1c3c39040894b1294016478790121b3c3608159200e091c376803f04ca24bc4fa8a05125a282c4788823104a21cc43b85bd208640f481c87f50f0a1e1c27b852505a249ac7ee46b78d921b0439b83b782b2401c37687bd0fca1fc413dd03f207a21dc4f1407184aa056480382471d6a3ae4811827b05160a8c809903b076e1c64144801d00de01c41ad836306ca0e141c386c110323fb4820803f0dda0994498873b138e12bc2678989059340e423585bd08f901c68118159200e09ec1459013076e0954151903b0e320a240368fe700de01c4010801d048e3ad475c83f30d6e0d7c1b28385070e3fb4820803f0dda1f4c80f8265059224a436c8a0f0de224fc4e2903c8fa7091c05282b51286282c49682648d6f1b0440c83510c0a0fb430f873a84f709ec35b82ff04f51ae605289dc8d6f407c35b8929141e24fc35c80a511a51ae60ac9007048e0ae43a4830d207d09ee13d8a0f12521ade0ac9007048e140482083870d6e40f4374825f04c22d44017804302ca23cc81c46b784aa20544c2838702b2401c1238eb51d721be4135825d04c22d4437786e323ce40e481d83bb08de01542e484cf092d09ae37c8159200e00bc021803f007640e47f68fdd08de17241354501848e1bb41be825e84f7404c811825502b2401c1238935127e09ec3e98365070a0e1c7f69041007e09744968a0b13d6277c280901f10521adc43990430d72234681f88cb8e1e1d2446846b988b24a3445188c08d6f05648038247007e097449789f5140a1bb435b82b90d72208a35bc159200e1bb41238009014609f47ee86b70e16209c81d85bd0de240e402884f89053056480386ed048e40f443b874511962822280c159200e091c01f825d125a282c4f586ed0a021d643a98829141114060ac9007048e00fc12e892d141623c453785011fb929be0ac9007048e00fc12e892d141627ac37680af05960b5c81e8877060e282681e903f23d6278e3a187648a0305648039023007e083c28080c58142044406249df82b2401c123901307e6277a13dc93f126a05648038247074209ec13c86b50e1e0024030903f1fce0ae4184901e8fa7404c12a87d306b6056480383f3048e277e4ef89e1927e24d415b82b50d6a002413e49c587e605648038247250e277a3e9c93f202609540ac9007048e008c00a802b02ae05a40b28fed007e27144f0835d0d821b3c404881b102a4104376838104c624b44978a0b13ea27ac4848a0513c60b2c0ac900707021bb4504903d10ee1f4c3b44a0982b2401c1c0803f1d6a3ae416b8fdd041e06142dc85bd140f40e4501c15b0931278e0ac9007048e24fc80f88d105721c3c05292a293c30fcc0ac9007048e0adc4ef49c582b2401c49a9013048e1ad413e8061138a3f9a4efc3fd203d277612382b4938b0c1480f8749062240fa13dc159200e091c1d083b720260a2c13d4985870e0ee40b3835e92ab1bc439b491380aa23ce2e4819c8edf1b643b7873691df1ba43b248ed80e20a22470c0552461237e1b2825102b2401c5a8836906fa40ac82083b7102a479a46cc8d91411236e50589e2840b0814101802c91a3092c49a893f04fa002415c48cd8f621b62465c2b9014a4a82464d03d10ee1da2448c94325164942444c749207d20a643b903c8e972324007472f82220c7a27dc06109f609f2359c815208114860c0841d037e113c1f54513849209f40308501860a3f9a27dc70f112113e62dc85bd2072108e237826b8a4a12620c3c6170b9d056e29085130ca105665829041084609ac00a802f009e015c0298fdd20723fb40ac8877207a1bf45829041084609ac00a902d02b609ac0298fed160a410402b90390b7a013c7ee820f005e004c211902d09f6061c1338383205609340ae81851206232c4aa834707ea495480f4187960a) (ReplayFast.packedGroup 6 0x60e0ac9007048e09ac46f8264818f256446780e300e240ac0ac9007048e1abc12c80c71fda05740abc3f5068d031e0ac90070dda4104374903d0dde40e4071825b0d621ab412380550b9248c427b85251fba028c15c8947138e23d4063818320460bd417c90131fce0a34030902d001e0e4c0ab819c8307038c0ac900705160444469901281c701c48158159200e091c0c1901305fe0c34185901f207e3f9c13d8943141624b4071418380e240ac0ac900706d20bcc80f8159200e060c13189291fce283c18888d0800f001c35d42f3860e40fc3878513126a283c49480712056056480380e386d2060a038c159200e091c038902d01c6408c14f83791252283c49a83b720260bcc80f830509f63f9a179c3b720260ddc17983791252283c038902d02b2401c0719023053e232c13192a2876f0de44948a0f127e0564803824705fe0c3418582bb203d0e163a980af05ae0b2a1bcc071205a056480380e320460a7c1b8818286ef0fcc038902d02b2401c0719023053e091c1fe901f06e2060c4948a0f127e145c038902d02b2401c0719023053e0dc480f81831252283c123830d13c2404a071c37705de407c17980e302b2401c17a82f92026098c7f3435985f622240ac9007048e0be41ac437781c601c48168159200e0fcc1fe901f06e2149c0c140e380e240b40ac9007051a499a06fc0df0026038a1acc15b1fcd0bce038902d02b2401c1bb83791fda059c82042d18e2a20641e088a110a1059e12a8166857740fc7f3827b8e92056a0c1c159200e091c0c1426380c2091c131827d0d561ad412f80dd02b5098e1238935126e283c50889291282097c356815a8307097c280825d0dd24104135903c82d327d44b6416782ca0e34932415b814a0ae2064c6690b9d01c61da8159200e01c47ee803b019240f40b4815b20821bb40b383f304aa091c179887704ca24b44978a0b13ea25ac5028421041e098c7f685b9070a479c404882680e3032481e8159200e05a40ad90410dda059c1f98071048e09ec167901f05e6060c064903d00e209ec167901f0e8a05a40ad904110ee0bcc0ac900702ce0fcc1238003007e0aec7f6893f070a283c4b3841f089e0fa213dc0c9207a05a40ad904104aa0564803827b005e010c01f90391fda11bc1c291e70d82206c17988771ad6223c3398671093109ee0b482f3019240f40ac900702d2056c82086ed02ce0fcc038824704ca24b450589eb12d621dc20f844f20863fe413d81410675060e3a2818304c9037661389288193059c06e83ff0191056e12a8387102a0d7a06ec40102cd03260b4807102b2401c75a8eb901ba13dc0ad835920723f74377804305a203240ac900700861bbc2358169048e0bcc13182650b7224c423f82f1938e2622064c159200e091c06488f1141624b4179826485a3028c050901f05e23f9a131c20f1fda3fe41c281db033503760b383f300e2037416882dd203e3f74131852085e709540ac900706ca0df4359835e84c70564803803b048e250c4a48a0b12e224b44f883b72076098c1b283870775098e038816904aa0d7c40a86b72081037606e875302d201c412a8159200e091c17682f305e2404c81f8fe70e1e018444187890d821b6c37d86f106be40e481d836500860a44131827d07734a6c49440dd81ba00bc80f816707e601c41dc84f30a4f24a4507893f0a430564803824705f6145e44482b689e70edc81d86f124ed0eee82086ed04c90ee60ac9007048e1fc43f0903b207e0edc3a481839252283c49f82b681bb037404f901f02ce0fcc038825502b2401c12381830f161fc43f0903b207e1b8c3a487090576250c505892d13b20edc003803f0d763fb4404838523cd0ede0ac90070dc6091c1dc418380e2059c80f83f307763f740c180dd00e211541dd8fdd004e05a412a8eb51ff20cec09b80bd0c7213cc3c486c10df21bec1af9041070a3fb42e983b7041e300a1ddc0710a66038a06ed01f00e20eec7ee853301b90eee0ac900702ce0fcc03882470076028c1dd878b0fe21f8481d903f0dc6145a1ddc159200e00ec0b4816707e601c412a8eb51d7221cc0c185210f121b3c368875106be19441c283870ce23fb482083b70776300a290c16902ce0fcc038825502b2401c12386c10db60d7c1b2838504ca3fb449683bb141625ac210418381460564803803b048e1fc43f087750eda40ec81f81830a2f1d2415d8943141624b41dcc26504c2237c1dc43598a2e149c328418382b2401c75a8eb90dde1b8c81c903b02b61fc43c4416982b2401c0b28fed007e059c1ac834f02d2055c015801500460fcc03882471d6a3ae45a88183207a0eec29090410df220ec4398865084225ac505892d120e09940c286ef0b72281a290c159200e00fc12386ed04ca24b44978a0b13ea25ac48485208a47128c27043bb841e3fe47ee814105ba03620c1c16502b22d447f680150046059c1f98071200e091c374925d125a282c4f5896b0306410443b8421041e3fe41dd8fdc830705940ac8b511fda059c1ac834f02ae00540118071030606fc1f6418382b2401c123925d125e27d4484892d141627ac374803f030606042dc820f107a3fe47ee88730777050491b80db203e13dc16443b98522404a1dbceb51d7216e42de90390df6280a0b3c071077601c40ac900702ce09541da835d102a)))) (q (q (ReplayFast.packedGroup 6 0x68c5c9502ba51a48dc109866d123a22dc92c8cdd1b0e40b481552598d021a9435091a58b4208ea816c3dd172540ae9468615116e19b448e923710ca222c40f8b932056369280cc661200f05dc24c491da51a4064456891d1b610bce33f82f2923b4a3480c88b7246e361c336867f19ba4a940e6833b123a17642eb902d143625cc9478452923b337445b81cd0cda07d433f8b25234a401c50d891d254e08642c180ef1b39401e53e886519ba25cc4d48453082a0f241e88d691ae60d240d99259103e20d46d285af0cc2170c0b6900724594a9e33f891d1432086410b80e501de17946ce889b0f1e48e28d2cda90e7a3634922857721f21a7c8d252a58c3a1a0411a92990d461cfc2c58cdd1b52367418c92450f2a43e417d911aa0334a3430e866d0d021a9411a901891fb264450688fca03348dc6c3928d19ba4a940e6833b254e484c06f8b2520323652953ccdd0e7a36346d48729235d4a9633686810d4207d433f85890b2a2c946ce8d95062e03bc10c924f24954a8e24e84bea543267447d5259911e0e641cd805324b140fe332903ea53308d4921529787a20c642294271873209c41cd528da51a369a46ac00f138e2352947c3d1251d4a562208db0a51b196c91b8d870cfe10546b49293251a2e4a949c65b03ea25b633f896ca51b4a344e48a1b123a47ec947c4391ae54a3634891f30c0e36944f8c83513e14a260d181c68b9f16c433885cea4f702442cf8152a4ef2c740618d6ea3df19fc8f7527585624032138c05304e149c60f381e903660fa2936c61f012205540a980ab01c2014402684db24d718040f45267820648524d8c9d313614066061906aa017411c80582912031267650d899ca4af1c4c3dd41cd86320c5c59141c3839a17640e15255916e33824bbc92d12ed234e2d888d2a497030c2ac812484b316c412c52498ce61de444345cb834a24e2243c4870b95061e2d88671106a061a91bc43f193148c6365802ca44725cc2294b058c1a2c124f8c5b10ce227c2906d16d05624832902c5852471480e2d889f0a04719f481149118cca030c4889223042147ae0ca818d00594106338888ea07f030c108503d89d2194281cc18b005929be33c865910aa29ba816c91d1432085c3188896a05719840bb81a30931408e9028216a03f06cc809c61903d50bce10b82f308a5401e803834900920e5a803c34907360e5c41982709ff302449154fed8d0222f45044fe7811e02240164eb791723ad619c846892cb28544b24eb38b5e11dc2df495b9436256a4daca1b136a179a6b5c849109a1b62677c6310d61173e30c85ce99c31a042cd861b0d41336e1b490d692fb25fc4be4cd99442268e4fd89a299af1de466ac5990a5d2d4603c81ca965b20d4338888a960b05dc0e34ac38186418a48bc67f122d2b060619060957f0f9c2344a6f912e1d443484a098b421a9a503c8bb140528164568a038cda1a924f8c1930b9d1ce638c873893c702c401649e180f212fa4efc861111527762c6854c93b3215435849d18cd6165435049c580f207124d6c477221926ae37b826e922f215448b91ee931f040c90d49899436286435846ab8cb61aaa3dac97312f6286c4e9891d13a21ed410b49858c7a193c44740c98b6203224b6c6ab0346275410b892792fe249a4b5c66b0b2e1a8a4b0c37d228925764908941875a24fe506895c9273196c30886ab038e24d64e6892d941a24420ffca1b03fd249642e88d1122f07c435849078cda23d6432888a91e725cc4bd8a1b13a624744e882170c4a1a4215dc2bb143123c60d288f08f1b1e3448e48f18c2219e40fd8889042d23b643488670db1238e2d8866f0b9d237e2d885ce91a712042e548d18356149a465c5b10b9523264e989d0914305941ad4889a412071a04ec1a30a4d026e04d801101391ed62ec86908f5f1ebc3da86d891071ea445447a38f3e1e8c36c4809879e0eb21ddc67d07751e3650d89c883ff19f40ff43bb8d22272450d81ff923a28641dd40f783fe03dc11244998c1a16bc24c478792fe25823adc85523e61ac43a8c9c90e47286c50c4721821e084235bc6730ef22232359c9c923e51ac633e8847112d1aae30886908a67128427045278cfe07ec10b45218982145e4d58a15131d144e50689ac89f71984279c5af0c12170c91491f28933170c0e384019356285448743bb842e179444b43b79356285448f4379836607aa1bbc0ef024d0dbe4e9892486b3285448b42f3923a0aee50d897284d7247450d891484c31a043c6425b8086098212cc66f090217320c1c081126a283c47141598e461c84302415784a21c8c476412f8dd21d9a071c2c30db1031e379873680e304bc06c400780e2001c80f407181c6056480382ef05fe408c1459012800f038c0ac9007048e001c505894306b2408c1459013061a0c2c15d400781c601c48158159200e091c496893913b2031c0ab82f505f20bec8098fe7207e0a3403087490e1e40b414084550742001c820818307d240f41b2826b04c9001e123836f101a001c132418382b2401c123818282af031c4ac892d01c60564803824720460a7c14582a3205a404c81d83bd061a0c2c38c903f1fce09ec4a4897113e2055c81e8a0910ee41043798737100611640c1c3e906ca0e4c92e8fec82af01c48158159200e091c0c1904106de2034132800502ad) (ReplayFast.packedGroup 6 0x1e5444e85e10a854d461ac8210a69f268c510889a8a4311dc32e85210b814d360779206a697014424a5349895648fa4d8c9b110f54d1e33e81a5108e4bfa9a2c53d2687336444e4939925a24e2943d2870b854d064c884bca67f192c298495391aa254a99ec01d032d4cee50f81a5136d4ce62a093379346248a99ac85526254cce95a8650a663192c297932f8a52014424b532d8e462632995c66506b2265c108862f0a110d36425834d10394ca6316889ca64f18c444b5325a49a1c8c677ccef23dd264e2f38993097d27ee30a89faa6474c5c8eb52fd8046065a136c26d1449145e28b85be836f06dc97e49399242268449c5313a6261ac2990c4a10a914c7e42f88c6a63b06941e781caa63713b42955319893a14fa98bc04b09254c563e384be93ef13ac32841bb837627da989ca2306de086a988c1030a954b7e469848125bd4c3e0818152a61b068c0fa8214a6171eac2a55229a45216fa984c65b0d2207d4983c9c9249a0852982c21104d709ac10a52cf8ea21a424d7c4770b82141c4ccc999135d27f632e8477259e170246ec8dd13f94c0e0da802ca603215444b52ff936e287c44e52fd869605aa97dc6ff0929431623b90c4908313a42a3483d90821b0441e52f98c5e14fa97bc68f2452170a7edc20f1fb54bce2e984b7073d26fe46a89bea5d70d2c01652e98dea125296ac7bf0a794a1e20081c4a4bb1d64165524780ae1c0c13a523da49a272434a522590be22a23d1c7a311514886273853c9437196c9794a1580aa1252508c7950a79283e37a8490941b0f549744a0b808e012c2e64a0180d618124fdc6690d4127de0db802c927319ec975490b8c324b5233cc679127123ce33c88f28f6b19e43da424b8496242a4fac5af244927ce33c922089e7195427949dd8d06277212dc6ef04b520a636e882882b709240ad49e9852a48f24f2c29d248d0ea612583a893b7092c94349d3848e497210cc67f043109e612482788d2b19e434a4343849a0d0a1a3c24d068d0d06126834084fb092413e428184920a0215cc24b05710ad612582b4856f092c15b42bd84960af223dc46b08f511f6235847c88ff11ac23f425f848e097a132c24704c914fe33d853e8b8716bc2e145bf8b5e16fa2e2c5af0b891a4e33c8692912f19f444b42158cfe085210dc67f0435226633e8898913b19f444e45458cf615122a1c67b0a8514f633d853c8a8319ec2a0425d848e0972480c9d31201003e505800e91cf282c47349639416258a4ebca111401260e50889829257284449549c7942227a24ccc9fb133123fe4fd88fe936f28344db49bb942a26ea4cbca15132d26f650d89bc92e325c44fb49c392e227924c5c971131523e64e388f891d3271c474490993ea242235dca0f0d751d2e507874a9383283c4f946bb93ae1aea4dfc9db0d7518ce4e18632937b26fc31949bb938218ca2f3c9bb0bcd26e64de85e6936f26e42f348cf936e179a007c8cf001d4bd642e81fb204509fe124827e842f19fc10b52f38c221a3e33c868e91a7185c33788d2913719f444d44878ce2121a4b5c68112d54ac645b92b0a05b16148164fed84723fb2450c255114128163428a04940f1a04503427b849609ea932c25524c9269634189a484eb093c13a4273849e09ca248c46f0921125e2378496903b16d440e416b8b6e05aa137c24f04dd0a2612882888d4f1a0435346a58d021a92351c6810d451a8634086a08ba716c42e945cd8b6217322e8c5b10ba113d623984f4892711bc249449588de12522a4c6830a911aa634086a8895b11c425642cb84a60b2a2a5c6830a95151e34185468a9b1a0c2a6454f8d06153a454c68511510d8612a836086c709541b1435f84aa0d7a1adc25506b50d7612a835ca3cf09548f342258d0e0892968c61b25a10e161298384a4b7094c92d52138c36484a978c1ad03d14bbe081923aa5db128c30252eb842a18bc29f52e9834a1a363088679039624d434652e789d214ba1a2c34513a94b961428724a5c7011404952e1828e026a96fc8810a594b763648736890f16c441884868f4720c441587a2a5b71db46b552d98e2a1cea96bc683094218124b2c965123d4b560f581ef03163f9a07bc68701ed4b4e03a847509b512660d28498a5a31a04335858f0d45172e33c83d50b95285e0fa89169337274c4cd49b19362285a4e8c68113a14b3e28b84ba8d5719e435552cd8b1e4b2e26e84db0de61c5c39b52c98122136a348c6790d214b1e11581eaa58b13a4961c66b0afa14a2960c3e306920e5a95fc3e30326407a95ec67f0346085a4d5c24f13554aee0b681c2a57324b40e552b78576114a95ac86310c21b624c8ca0d13214ace49a81c292ff22ac42f86b6923725fc48d52558cda4952958c66d14114abe22283eea05b1eac81652ab9156217c441491d923a4aac6c352ad8d0219b445b86a49433286c33e8a19112d280e3408a0291071a1444152ab881636024acca0b12b14aa63bc85baa54f217435852a58cb621740fb83bb87764a3e2ec85d720454a36061905ca467089c0d78687066203fc0a982250112023c0fe9232a46f06bc343863d01fe0892504c681045e282290bc761111927c630c89f0a05b1a1c81640d381a600b2816c109242d17062d785c0a0571a1c336861d04561a9248ed02b246e361c48e81f519ba40b46d4831905e6)) (q (ReplayFast.packedGroup 6 0x6440f44a198c1e15cc50c549980961bd42698494a92f0b4c02780e0a92b52541e683cf171152565cc83d519d951c6a38914922560a648045471a8e20a341529014a8e340bc1479172a01f1bec37f85baa007400c1518297055e4002801d00305520a448075003a8e2400aa49c701072220faa48c01501b5523e7fd90e9051e4372922d2451b5152360238098a9170e7c0b28362a913004400e8198a90f1f6c4aa5485963e2fec0618d78a907147c2d45481840e1942a3fc1d9012551f633888f4a8f71bf448250538dc6099412f803f00760a8c82952f78c124bda93bd27717f14f0e30493c2a8f3030c09454778afa1a82a3ac237140d51ce380826ea4bb02bc92e5471853a4492a37cc1b18760cfc615546d80460672a35c6fd04dd51a6026819ca8cf19a430a86a48e2b1c5442854658c421a3aa31c6570d1d518632b856d0d1d517e05580daa8bb02bc06d545b841e48729dbc05300ae173260acc150ac230623d1d3b70d210ebe44687a311150936124824d075d46fe8df89caa8b3196434754579246268c490867f01de12744db86270a7d4d4648f80c30cca4d42a2ac62d0a79514e51089a31421514637c883aa89b185433488cb289a237aa27d1f91119513602a8196a8970afc1715449882637029d3d3a723f5204e95a881289e313c401654478c2e0962a22c04d00a217323d1c85f25b61e8aa21c0f901fa00b29f5c04f27d54fde2ba93f6a8831844348543fa35a046c839543d8e5a270c499543b90ba2862a1cc64b0a5150de2f8860109bd4926294864b24914ea69d491eea86b22bc2dd5405a86a0daca025435a1360dec86a543391721adaa18c847075950be2cf8154a85b068c9e7542b857e0b9aa14c6090cb6247c9268359244e272410885c109fe1a3aa13c673284b1e0c4465423881e37ca33cc1a50cf1508602280daa83f139c2a0541d8ef62232a0dc79511354f8e0d293e2a60736e420d8e10a5ab06e49814a118ad2139c24e8a10935f15a427392d5135d502e335940aa833379c3ca8ddaa82f05dc30681f51111431e23b90c6a82b162c35354138f521ffa9ecc66b27b1504630d859d0d51264e33d849d1325401e33081a5200d503e0fa92bca81b1dec2dd540b8b2e1a9aa04c61b0b361aa2969c49b25a5501e27a8650a77b4ef410a45bf8cba11dc2df540586d24252444c1ab111247baa01c77b05d506f60b081bca8031b2441f53ff8e0209d29fec77b05c54fee0d1888925794fe602a8cdea7ef01e434652ff893a4bfa9fac6230d214fce0d581a516fd4fc638b87150c094f069e08548a7df15a429053e1977a184474453c18622151a8dfc9970a1945a637993c092c345a41b68960a2d346fc8b44fa39f464f829f6c847143328643474fa386da3e8a9f5c6fd05be09d29f4c1a5038d4f869f09102a7cf24d434853e588ee17029f1c1a319514f861b490e29f470df486a4f49a7c23e8c1be8f48a7c30db41b48f569f4b3d641b48fa4a37f0da48df53df857e0b829eec2bf080d4f6e3c38a24a7b3165435353d78c361a929eac941143d4f4e939894ca7a315e434953b1a76213629e7c1750cf14f3641985baa77305d49dc5331a4aa19b42ca877926621ada9e2c4271b01286650c89c8a7871e349d5530580ee070a0cfc6730ef214a20cdc19f002a066a4f9c56f018627ca943c1770cf126ce084921a91eb36946c393c3046208e460489b3172632643068177117619b433081a3164a1c8440f88f51b024c1404e8d8d279a24824d9cd8718124f0c9e2891b9b5e104c2128d808e43068c0fa860d02ee198494385c3135226cc926891b0e4208529e6c92d13894f2e45a8db0a78b4f145c982311932068c3068177117619b433093cb1ae64c146c68079250e071440f890d11ea49344688d80a60b07d430d92130d4236542c180c3260a36729e5c23916494f1611893c51b5e326450b8d72a78b4f146d793c9882636029e2c42b1b614f0e6d28b931b0e4f0c21793c4a78f013c06c53c59812369c9498c98a78730245c98da71ae605dc2e58cdca7831bc42dd53bf8b121eac40253bda66e150a9ddc6390d414ee61e781c6a76f4c944e453b58afe152a9d9c06925c54ec60258cdea75f11cc32853ad80f6049a9d5c6550d1d4ea63c691f2a74f07c444d53a583f6272492691ee92bf257c49f836f19df287c67753a383f621741dd535581de4d542a0412381de048a9d0c0ef04294e7e150919ea73b01dc506539b931624ca9ccc7b30f5a1b629cbc6fb09294e5623b817f13e94e4e4ce853ea72307d410b5319895a1812982c0ef2609266607793188b7f16fc4cc850e9337266c511538f835627649c6c847136e287a90bc9bb0a1a214c90b5357a6ae08529c5c4a9020e48ea9c4d24b0f8614328ffc6f323fe4e1e364883aa0eb1d8c83a521fa43e1a429c2c8c90d21204e409883aa70706c404b53818ef21dd424a537f836607ba9bec4a10a8d4dee07b890aa6f318b4286537791921a4a96dc77525b54dd627389bc8c0717bc30181e8a6e71de42cc8806a6e30144249536f80a24db637f8496a6d703bc10c5369893a48829b3c4970df614ba985c57f09d24c2a99fd33f111d483e2bf920ea6cb1eac4ee53638f1a1a3a9b0c5ed0c0207b29afc4e90a9d4d763818cdea6b7268c4e75359835e07ba9abc5e30a7d4d563178214a6a7) (q (ReplayFast.packedGroup 6 0x3a40768a2712c6101c7c28b1987ea342a513c6870d02321c3418d3902762c4c0778ef101562c32076c2df05b203a47c9800f0fca1a0c32086870c6a03b4513838b12c6223c7cb813b10ee323458c80ef1a7d289e34186430c82101c7c283f509fa341c583814301aa3e3c4e7c5551a09258e7558f930c8217f431a85eb07120e2c1c18f11111e3e5c7c481ed064f21dc64240ed85be0b640748f93001e1f9434186810bfa1a1c2f58ef1025a02ac085805b00ca01b47ae8963139e31e419383a104f224dc93980ed13b5273e34186871906158c09288fb11fe26744e786930d2a188467a43279d56190434285fd0d0e18d42f5832707e607ec1fa8a27089a245c7c2845708be0e247c481ed111a3c44642c1c11715258e16c8ef1015604b41338cfd01b503b61fa8f85085a0e241c181ed048503a63f280e901da32144b14a298c8619045144c85a99633f46428b1699fb035458b4cf58baa14fa642c143025a3bec2aa8d3092c71a046a640ed81d21a04076896318f232146a64a2783f6086492689c90d0633d45139206990b07ec10c924d13921a0c9038a271a7931e63428d56962318249d549638d06190c32086850d0218d42f58b111aa235046898563080e0d241c4838b19fe237c0d589631a912c4616f86430c821a0431a8b111a16101c1a4838b19f2223c0d593351a9d2c4616f83278d06190c32083270bca211c10d924d1392289c6838cf514530d242034a278bae158c34a43279a1e1a0c32186410c6a17ac203834907120e2c44788df064e34fc67e8d470ac606ac4b1c60927561e3410d432790aa29bc2ec8609262633da076c2df0c86190434286810d0e18d42f58c8f190e03b463d840706920e241c58c79111e237c19340ed8d0e1a0408687e504821a1c3408c870d06320c2b18a2881d3003c3f2868701d204ec076811912c6109c27e8a2714532f1c3438681190e1a14647865b0d26272439192a7085a31e2513c6830d0a1a040778d411a724a945f449638fca254e3408687048113f6341868718f603bc6834327990a1d6c64640ed85be1a0434380ed048103a63f2800f01d2113c05282df04d203b408a8ebd0e8a0ae4613894b06421ef43e187cd1d7e4a4475d40ed889e02949e9831f0d6a1d143a4894f25164944a5f40e98d021a1c12082df04d2190c32086850d021a1c0a180d5047e531432186410bfa18d42f581ed072a0e240c9888f080e4fe402084511f5e3e6c7d98fab1f4e0fd443b84fd1c4d01065f180339a46104c680400f85be1f9434186810d0e530c019800f1d520104777811501d20904a63814301aa3dd47bc84511a3a34642aa8d1681d33df432085fd0c6a17ac1f3823303da0e547c0888f10ee2c62020cf7d0d0619042fd86810bfa1a1c31a85eb025a02ac085806d04823d6c1f38f7503da0e541c48f81111e3dcc1e38877074633f2007c033037e0b7c7be826706ca1a0c34086870276078c0ec82411eea0c9c067800f161a3bba007c6830d0e003c0208af301e22c3a020c6830d0e039c0748c82801f113c78786830d021a1c31a85eb12a6025c02d80691eb609241ef81191ef216ac28d87bd1eee1734190846b0082253c076800f17d205cc69b43df889e0c7c4a7896307bd254e78786830d0e17ac12c8e6d15e628a45878ad9144e2c44079817302fa254c18f4e6d8d061a1c08c8f790b22135c2668f7b1eee1f34235804101da34ea193c13b01b639b404f8eef064e3de408c88e6864f1a043438241089e3c3c34186350bd616a4a5987bd1eee17342358041299603b45798ad9144e0c9c58880f32991532e3418d3c81db03bc0768a49178e321419094c982e6254aa63c6430c821a1434394c587060f8c699c407089900ce69980331e1d2c36032810a91cf1a0c3408b13161e1554586403385be3df43408687047e08f4227810d0276050c06a812d1d523de4777805d00661f3c193894f11ce020425784b5096e3dda699c2df1efa1a0c32086810d0e18d41ca823d1f02223c0a180d510ee3de46a78d3f0aaa34caa61c2cd1ee20b6476742cd859a0b4c76854c19da20bec76f54bf9f960c347b453d3a7a60c7a3f2c2691d920b4c16f82d91e4a3cd479394bf1e5611443f28f3729821ef43e692911e6153067938f2b08a21d14a6047e58e8a1f0c190894b129a309c4e382b707ea3ca41c58f390dca1f92a60c3211296309c15c80a506223ba2a5fcf351e4a190c320863507060e4479484071e72223c1fa88771a2152f601d825ca97752ec7d68f8905463d2a352c61d0d490ece0d5895f076552eea5d8f91054e3d12a5dc29f055a3d42a5cc2a305524082a5bc03523c952d601d91e4a967133425b53d3a7a60ae2a58c323250209f285cd4b121720dec89e54b186d60da485554af8c3a08d44b5523d81de158c91e8218a95b187411b81eaa8bf183c732435f902a0d7a736c0450256517a72dce5b1caa156c7364e518ada3942a55c5570aba394a728c5610ae6394272dc5550ace396aa54c74d0f09529e03381d129194cce33993328097134c37a804b092d048e2ac81228b7f182c2df54a58c1e156c34754a382c602cc01654598c1e5162a50c60f0d29527e2ea85e30d1e1e3410b535b8ac21e54a4e889d0bae1784347935b0a7952765108a231346232429e85d50d1d4d3e3ca8a11108e4d3aa4dc619011e) (ReplayFast.packedGroup 6 0x3dea006c2b70572027c006818501b60434205831e800b1bb437186ef0d5e1ab436d8365005e000c0028035007e239c15c894312b231e478b8fb9071a3e741fa834698f3149424a894f11c23f1ca4c8ec0929f3a842698f189297091c4a7894b24be309c12d825d04be000c01a803f0db61ab437186ed0dd2236c16b82b911cf3ddc7878f810a4a17249fc48db91b63f0a3edc0e9062a0104007836505d61f6c3de940311ce253c92f87e584ba1f9412f48e78d0a1a041908ee5089e230a3edc3650d0a1a043ed825f126224ac178894d1dca239c22788c691cf1a0c3408321063e1f240868ed90b5616a428c84af09ee3b5c021847a8fb71a1434086ed1dc21f6c77247e58dda3b843718edb0dde3b5c01a803f1d3a1f9476347db910222fa074c8e705de0d9402088e701d224a461387db190a31e413182fb05f23c0263ccc791629321617d8f7e98f3029415c874529820b74a5f47db81d224a4613929b0fb61d2413d82b900121b7458ac2f905ea3bb2473c041001e0d947688b1505c63dc447389292536309c58ccb191f2a0c341888f5d04c63bc258cc74904f60ae4778800906161b747ae4b159da201041b282d71f261ba412f8b0f92524a6c18282ff060e3bc47ae8f95144f018436e49cf80d200b24e3cf2708be3e624b1c06104f124f693c82790e1e01847ca83091de1239e12385f90bf617f42f5825b04ba14047c5803f1f2e14944708f1081d3091c12d825d04be00d401f86e30dda1ba407488db05ba3b5c74e8ec70fca3b8246dcebd1e363f347db87e58b92012a3edc32d06520cac34186811d9e0b747be86e90e86097c499929f0fb61da43b284f70f8216a47bc47db8d0a1a0443988c51f0504e6030827c81d33f0c16e8eda8083003c020813901d23d543ed82fb1e891f6e395831505c51cae38986830d0a1d343ed87ba81d31cac7a187e505ea03a43878f408fcb0b8c34286811eb21e6e3f688c68dbb1c3c13e4139801e010409c86dd0e573c8422f8f588dbb003c7a986850d023d6446184fd8ef6231a167c0ab021504e67a887611e860b8c17d80e90e123d52074c2f505f60be47a08f551dd6494493e827a8083003c76586850d021a1c16b82cf1ea63d1415f82c3008203a422784511e423d2c22680f387c608fa074c2d71ea63d4436e82cf1e8a1f3416186830d020c844a7894d11b64a2c4e380e901e63d5440087430e121d9c39684f7095e1694068813f1d4a12e47a6849510521bfc43b8f5681e70c241818eeb1e8203b6030870b04f903a67a987cd0642253c46d86dd0e561a0c34287070e121eec7aa404180820bfc7a040418d061a141828eeb00823d5438987bb0fc63d62020c7c30e1e1a0c34080612962043408a81191d4a3d3c26b85ab0fee3d62007c00f05a60b3416a8edd008203cc3f282690d0e0b0c09c8ee501da13f476d80e90f9a1f9c64444fd8d061a1434387f719121f0c92b8ede81db1a0c3438c830c7e18d407640e982720fcc1278687149a19042fc85fb0d0a0bfc22f8725089a1b64074882d069904e618282ff060e3b147668edf00c21c3c13e87430f8624f4a58897101de1e6a079c6830d021a1c69c8c87060a0bfc1838ec51d9a3b7c07780f304b10106007868100820afc6854041801e0b3416982d50fca0afc02040ed9db214bc2aa8c8081d31a1434088c31dc9010676e804101d23a74076810d02723b1402e82ff060e3b3476f82598e1e1f0ca5840ed960e04541828ec481d31a0c3438147160e13f476280b5161901063418d070c7e18d476c852f139d003e3f286430c821a1c0078ecf008201d4076816d071207642038ed301d20fd463d8b83034618440e2890f06b22f840e0c1f50cb60842076c00f00823b3c3f286810d0e03b422781c1047a043419981331da23b1405293d3063e1ad43a4894f1dbe4a2c928830d1d9907063f2800f008218d4076826706ca1a0c31f8681037e0f9c1198ed503823b6412c82e7066a16a42d584cd0a61096612c87f31dc9096634186850d0216a43c188bf1dc90706076868303820ca476882e707be096423385630ade34b2233c6830d0234e42ac8d2e84b31544341863f0d0218d42f5877d04b214ac0258edb0fa2352c2b18d3a87bf1a0c3408b0f1626239c2b0877d162907062a886830c7e18d404b80651d8a070476882db066a14bc5a441c182320f7a076c6830d021a1c11f824103c602440a381451daa3b6476884511a3a34642ad8d148083003c0768ed11d9e1f94321864105ce0704020896308ce0e242038ed307ea343a233c5fd0bd607b42334963801e3b84767826904ce190c32086350bd60e0c1c784071da63b1c46f83f51a1234442de878319be3b5a020c6850d0221cc772804108ca230a020cee510e6190c32085fd0bd63b54228846703da0e24203845f0081119e77286810d0e117c11f41c19d3a3b3c32186410bfa17ac1c8838b072a07b476a84071da63b1c0e083f5170503b60078ecf0fca190c32086850d0217f434385eb05b63b7407684071da60fd44b18d1110ee3b947708467118a0e441ca833703da08f24b1c6410d0217f434386350bd6223c4468391072a119c193c1ed047d03b676e8e9d0c8217f431a85eb07120e2c1c18ec7111e3b840f683271da903a676786430c821a042038b191da5003e3f286430c821a0416f82d9001e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c42a83e31a2227c4684860923e648f44e48b07249a1c8c10b85e511360cac3ca8d0d0ef60b9c447838b05fe0f1a13fc5fb0d0a17f4343844d06160f1a074c6810d0e0cac120409f8d0a17f42f58b1b171a29c47f381ec8103017c36e40418d0a1a1c22682ff074224f47ae403f889a003e17a83c6801b20341a140058082003c1b280e9062a0014006803504ba24a4495929b184e2534040809f05d63b7c395803f1db5027e007804101d200140068365006a0974494929b184e24ac4a6808105ae027a097c05f04fd029e3428681118d027e3428681014e0c7c191844f0f7a027c4638fd0814f045409083050d0a1a047808efb013e0c842278f050fce231a040c315048e0b8c17080a7025e0c3c39583110102045477e89e51dd902063a6872b0d061a1434083230f7a1eec383808113ca1f447b2851f1e46050c2d4430f8d061a1434086871ed6017c13c827d07421ad415b83f3089a113c18f8321021a04843de83de825f0c2c3428687025e3c0408a86b9063e0fcc1fa844f1f420efc226412f8d061a143a6871f0f761ef43ef8323022a048477d40a79efe1cac7bd89e5061a3d6a006c00501d20c54020800f06ca003417182e1014e3dfc75f812f01523c041318f6b008a1a0c34286810d0e0c3c7e286e304be24a44958c27129a1ae41f983f51f420efc226844f06421ef43e883dfa9063efa187c069012e135c7df811907bd02a634186870151029e34186870e56029c7bd8ebb061e02a477e430f8e56098c1868f66814f029c75483111d3e098c1868ea6814f1b8c12f892b129a1a0c343830f0846029c054c0ab0151029e371825f1256253405383f90641108e34186810a3e1f7c09f85a8814f1b8c12f892b129a029c19183f98fa23de477d82631ec90c3e3a686830d0a0c3c38f87bb0f7a1f7c1908323014f0434053400d800a01041b2800d05ae3b7c3958edb0dc6097c494929b007f00fc1818ecc807f1c2c13e806106123b12006c00501d20c54020800f06ca0bac01f892b129a0d94006810d064600fc494929b013e3afc097c13b1e6d00361b286830d02003419087bd007e24a494d809f1d7e3f2c3e687cf1f8a3efc26b85aa813f1ef434186850eb20c0c3dd83090e0e1c4c04087cd1dfe04e47b440819ece04e477e400d889e0d943428687057e00fc228892907f24a6c182844d060e3c041d08962800b00141828365008203a43ed894b000a0b5c0068081013e0c8415f812f089e11441fc409f8f86027c75e412f825e0ee401f4081821a020419187c31d790fe634286810d0e0bfc2268f611e460f8c121412f8d0a1a1c3878a2724f23bfc1d087c3089a113c190403f848e096c12e825f0a0200fc37186e911b5029e22786810d0e114409781191dd2029c77b412f8d021a1c7978fab014f078c1214081821a04fc0408322813f1a0c34087bd0f861f1c04085ab09ae3f0a006c2d706ca252c00680810646045409083051df502063e487c31f7900361b2803504ba24cc94f893111d20bc405782d7129600342578709013e029c0868131064602043e1805d1dfd029e1b2803504ba24cc94f86830d0216a43de83210646045405386e90e861d94439844f0d0a1a0446183051e09029e7e187f71f9d027e01a86830d0e13dc06a851b013e0c8c04087c300b60174053409f806a1a0c3408687022a027c120823d089e06fc19080830f86016c053c10b1dfd027e79a8f2d0dd211ea006c6830d021a1c00684f701aa16ac3de8321089e090479a8743025d003634186810b4a0fe42d1400586ca010407487db12960c5400782e3000a24a4498929b184e270417888e9001a108c3778043013e029c29284b50d5a147c23346ad9ef21d2413d82b91df6002436e830b1ec91496341868708f613dc2338525021a04540908efb0156042c02d806d0dba3d92292c32301021f240048f790e920ae2233c6830d02168c29283f98f7a043419140a780ea1a0c2fc86810bd612bc26d84df0a3e1fbc2d4810d028604c4040805d1dd1027e21180430dde1d844a5809f095e1c24053409f88ce11ec35687c907f2147c06a809e8d5b119c341868106460434292809f0abe15d473f877d1cd5149634186810a3e169204fc6830d0e027a233c6830d021a1c27b83f9064604342d28467013f3de475c874904f60ae477d809f1619119e34186810ade15642b58e5887f31a0c34086870f7a1f242d18f791d721d2413d82b91df6027c054c12b1619029e21184af08fa11ec2d7865d09ee19dc292874904f60adc15c80a9014e119c3e4850d132a0fe44de44678cee0c8c233850d132a26744de885d0f3a1e64386853e8a4b3aa47bd84d71ef21f2419184678ade119a211c6af0e923dda006c00506ca014429286fb092a12bc36d8709001900161b2825d000a097a006c6fb00a2149424a86ad0e92108c1b286810d0e24a44978c2712120ae404f8003001a253c0c980db021a0c7c191844f0f9208fc798949909963ae236dc365095e1c243568749006a1b6c06e825c8d5b3dec47386ac8e131b8c3e38709287a097a36dc4af06ca00d412e8931126623a44e186db0dc61f1c384872c8db71b6c7bd88e789963de43e4812106451b6e25780510572027c0048081021a036a357cf7704f60ae477c80090dba0c2c7b1400d80a2149421184950b720034356cea909a6) (ReplayFast.packedGroup 6 0x101c12a834f127a24243b780410716289c27e894d0d5a1c2c2d2875b146b0c8c4a9470b8e160012513c6410c860afc203876f0712242449e8a2907e60d9451382e7146a3c94784824b1d9129361ea9416946b1a042fe86870bd6169412081ed0266258a513c76f05be190432182bf080e0e2448486810bfa1a1c2f58a270b4a090409d81ec944f190431a8643057e101c3b7838b111e0104134893d06a20954514863f0eb6289c36c875f0f421cda513c909000a1c64397c72f1e4d1d6e3428681150a2ab45558aa30eb62a923b7c9090edd270e3658287005927067a28eab05523e424dec04500d2024c14480cb2461258e395894b0626253e38c828891cf239c4a6c6810d0a230c7cc493d8d021a1c484893d047e14924a5c06900ca0c4a49ec9090c82190c15f8407069e095451486830d0a1a042fe86870bd61dbc1c481eb03da090426b8133064604ec36586d105ce0a2418987bb0fba003a3b7c6410c860afc203835104aa28a400294bb05c620943788719051200843b749098c86190415f8407145200143428681070e0e0c1f784fd11863e64473cf3f1eb2078c1508ec289fb190434286810c6a222c27e888e817b190c31f86810bfa1a1c2f5823f04820c8c0f6818f005a0b0407c80cb01790c8e321863f02760c8a471c5f90bf617f42f58f4d1f160a7c7d348dba5160a0206ec0dd04c920963ed8f891e8a0a347ae47db8fb63d0414f8f608fb70a4c1458f4a8f9f1c643e6c06905111f1e3a282b88f3b3c541498f0c8f333f141568fb08ecf230c79f4765855e3a923accf231e420a3c751474d84f625140b4841f07ea0efc7c2445d88b6117479f472f9e460a4c795472d9f660a4c7b6470d8fda3e62385cf31055a3caa356c70b0d5a3aea385c2af05563eb2384c6db1eba3aac1478f448db71b6c14582951d491b6e75382a11e811ae63a187668d5f14e490046ad855a0abc75845a58d021a1c11f45018a020ac41528f508a033aec1538ea48847011c04b43f99d860a947ac43f79002051c0f6434388be3caa18fcf6910ee3db2187cfc310ee3f1a12cc259061e3d041518f66861f0a5c1458f5084b33d147c882911eb9027e76a82931d9901fe32086352839002e0f8889c800b0014005825906ca113c213842d061e0c7c34286810d0e027c5fa807f178d027e002800b04b202fc1948427061e0d94227842d063e0fdc17386850d021a1c209820f068635446478cff1ab24a4c4688783171a34d44f89429013d0d0e3408687191601fe492807e863f1a143438d1318f633c41d4894502d2107450b841e861f3e0c22f8f2484c7115c22c8f3e84b3002c194800506ca09641318f45161e52f2131c365061e113c18282ff060e117c131430f9e420c1417f8307297a3ba4791830f1e6d09660058329089e001416a830505fe0c1c18f845f1e4e3ba479a8f231e6e04440308258863f3e64131cfd11e0a3dbc51392810e5d027e6848cf7124a352203fccf119f24a945ef40418c6a17ac1c4838b11bd002e04f836500160cac4a98f2105f20bbc17a8ee91e4a098c791400b80fe002c04f8005017e0d94342868705c20afc22682ff060e0c141da8467063e11447a28041077252f218fcf4b1dee3d84a5e830f8772289a079c7e91e7d01fe04f8005017e1a0c342868718fa349468c807f05c20cac1968b0912a6347c07787951dd20bf479b407f857e0c7a005c00b0c8619049ee831e801701fc340800b0d0e03cc04f8005017e17ec2fe83c705ea0bfc1704185866e231a007cfb508a23e62005c5fb0bfa3ca40058f2b08a23c9c007807f8c861904342868727ba1132005c365000a027c79094bd126223a44979253121224a4271803b0d061a040c283931e721bb4406830f08160d1c1a1800b07420fbc0df81df1d4601fc041810d023604742578f271e5e0cb42d5430f901a1a14340868717da2f1c5fa830f104a19549d187a306850c3e3048824830b0d94784820f02ba06140c0860d06ca1a14340868717da2f1c5fa865508461e8c1a0409f8c861904187809f07064f7204fc3f9061e099c1278005017e190c32085011452101c1c4834f013e169419680a71e7d169604f85259e4e1144795409f8c8618fc34085fd0d0e17ac11f824109ae06fc0f6810d0266024405e802d013e297c5328a35149a298c28fc65b0c1e1e8a280c2bf061d135e34085fd0d0e17ac11f8241011207b2233cf9508a23ec21fcc30f0c8619041fc838b27b90fe63408d1d17c6196c3438c7d03ea1a14692830f0c86190431a83f908ce0e0c20382d5111e348c25ac8550775119e3408d1d0c6a17ac46f8d1b0c12196c3438c7d0d0a34941cd83490f4633ca1fcc30f0c8619041c493dc861f0c3c18fcd010d0234743428d250d0e31f49528be2861f0c3c18f83f90816108e34086850bd62fb45fa93a30cb2195c32a8bf317ce2fac41a88e287f31a1c1fc432382663f9c16080bc863f1a1c00280bf061e0c7c2fd85fd071e0e241e382ff050a0bd4173832307f3102c5e343238bf619041c48395103a093c342832308162fd2191c681064629945f691f907bf104c6a74323a54a4e8c51a865923f22fca190c65527450c7e187840b0d0a1a1c5e38bf5124a2f7a187c6850d0e11345f086851a261a0c683868718f61a046858005017e19042fd85fd0c6a196c94981f50776)) (q (ReplayFast.packedGroup 6 0x14da03fc2cd001a109c227836505020e2c1ca807f1f123e4c7c28f11036e3dc4a61820f18560e8c17f8f5c836f057434286870e8a0fd415b8943128a25640b48341068e10741d283a7101e082c71b9023196501fe140838b0bfa190c1ca816b000a0b341348267049e0c3c03f832305ce0c940db84fd0e32270c38f86ad1002033ca5944fd88de0e5400282cd04d2099c12786810bfa1a1c2f582890db201a441781ed19be035411e84fc864b11bc00286850d020c9400d80cf0512337c38c8835117e3ed41568fc8864b270c016873700d21ab2191c2ff061d01fe187807f05fe0b9a03fc005001a093c13482cd05020e541c585fd0c8605ac18783230bd618d42e682670d0617e4340832500d204ec14480970d921c644e184d91072033c2d488b900fd0c960028269061e17ac2fc86ad0e321cdc39d84db0fee3ed41558ec2864717e42fe85eb08d207ac17f82e7137a1ab438c87370e761fdc26d430f85020e2c2fe8643072a05ac002826904ce1e741878323063e1d6c16980a906261c4c39b87e30dbd0c8e51485a50c7e18d404f85310a06083c62d430f863e1e743ad824f0bfa17ac23784d3061e1cec39e81eb06461e9c04b894b00ca0b4c513809f0222083c576431f863e0a4c14a8eb0863f3d841558ea6861f18fc31a84d32932026c39e80d519a90a0600282cd04d2093c006844f06ca19042fd86350bd60c3c2dc80411196237c40e846f032606341408325063e16967d782931ed10c96320863f05fe0c34173875f137a1b6438c86ac863f1d6c396831f0dca0c947cd8f61101a0a544138eb124a6134ca4c89ed0e7a13dc3de876a864b0aac1498f5f1d4e2034269882701361cf4929810d0f7a254419242818bd618d4465846f0bf6190440e88df0b72003422783651f123e5c7c98f8510ee1b94406882713fe236494d896f083e0fd47b882c305820bfc36c91eb1eba1c1c02d83a305010c3e002800d04ce09a416686410c6a223c21389c70b4a0c3c33b8641001a109c31a888f0a6d19de34286810d0e37d47068e091c2a0c8465545378d0619dc34286810d0e38d474d8ccf1d263a1474688d110ba211c0fd81ab0caa18242d7891f124226ec4db8537293d16962d287370eb61f3435645a58b4a0a24397845f0dbd169627e845f0b4a1b7e7da82931edd169600d806905fe0c3435682e710061cec0a1859101b513f6795872f055601a4751431f8e5a0c7c43b82931f5d0c3e27e88771f5e0ab4149830f0e323da227ecfb30e5a0ab438c830e859b10b400641b78c8218fc3d0875e801b001434286870e16003416684fd089a0e840db85a50e9a0e2c1ca82ff061a1b7a2d2c1b70d0e1a1422694bb104a1bcc14282ff0e6e1c3417144fd800a1c2c16687db001a0d9427e94bb104a0a1417f830b077e0b8c1cb839912aa1df447088e30b4a3c8227ec70b0fb60e84006874d05fe0c341df86df072a13f236fc3651e123ca47928f3702ba0fd43a486df056d1d3600682cd0e5e00122d2c29f0dde010c7ba8ef71f360fd43e942cd801a0b3427ec4fd0a731a043428766859b0e4400682cd0e1600143428687017a0fbc233c3bd1e460a2c79042cd801a3c9a0dbc4fd129902f61f1844c801b003438586850d0e11341f185a4801b16943a6846708a2001438583650ede1f6c3a6800d03b2003c27d846709ae0b3414182510c8606dc1df82ff1f0a3dc41fa8a9f01790b36002863f0bf617f431a8825078e0e2c020804b06260b4c16a853108a23c441668f8d1f2e3e4c10785bd0a06315a26bc13312a5119e1b280050e161dbc3a6800f09f61f6c321800d03b206dc2fd85fd1f123c542338825078e093c1c580410e5a012c7d385bd09ae02a4169831289af001404f84d7017a083c51f44fb8fc6029a233c3a1077e0c2c17f830d1212119a006c74d001e001438583650ede1f6c1d086830bfa17ac0f6816d12a606240c9893d146a094405e83bf04fe0bfc1868467001a0c642288ef71eea3e6c1fa8a91152e14e43fb8faa801b1a047788f851ee209ec1fa894314762a4c54a8959001a13ea51ac5fb0bfa20941c483c6927b17e42fe8a348e9b1c2c3ed85f90bfa1a1c2f5874d14a6295449e81ed12a6062405e8a35850603f4039493d8d0e2954529864303b206dc51a47db8d0a1a1c226474d86ca0014385876f0d0a1a1c3a6844d0fb617ec34286810bfa17ac1e38251050624f40f68189017a28f45478aad254a2a9249ec5fd0bf60f1c14182510c861a1434086350bd607640db80bd151e2ab455293a308de19542e68aa28fb700142fe85eb04aa0efc1a587db00820e2c1c4872d03da1e74025893d14533e9c1498f62944f3bb41498ef68e9b0d94002870b0ede1a142fe86870bd611343a68255077e0d2c412804107160e247cb81ed1e22012c7c6893d8b7a2a8c51a474d8d0e1a1422683a10bf61a042fe83c704fe3e1417f830d1de23dc47ca874d04f60fd44a18e1b1c42256432c88550682057c1dd476f8d0a1a1c49e8f891f22113414d82b107423d74755830b05fe0c341df81d91de23dc47ca8f850ede3c4249ec6850d0e1ab40ec844d07421d6c18582ff061a0efc3cc8909055a3e7c7bd8f190ede3bf2484cf151dee3dd47cd876f82ba09ec1fa86df8dbe0d023adc75b1ec20a5c7d6475b85260ab47b3470b800a190c32082bf1452) (q (ReplayFast.packedGroup 6 0x3c8a01dc52901c100e601c80e900763ba417c8524807700e4074844f007604dc26b83270c8619040ae838904ba09fa0aec4d7000a0c8a09bcef708a23bc201dc44f12a600e40748005026e051477b8e9f06820bb4775403981d2113c1b286850d021a1c01d8383071e0e441258ec51dd23bcc7738f03047e00e4107815d101a06fc1f18181089a240c1f984e3068d092e01d8383089e190c32086850d0e092c226825d860a101a125c44f0d021a1c121c3e3047e098c29c403b81d2113c01d824305f23baa121c44f01d200ec00282431dd20e8c74f8cdd051e2c52121c44f01d20be401dc3650d0a1a1c01d8ec91d8a3b44765824b074e11343f2830506220fcc4948ecf1dbe309c099c749056d00ee121803b04f23c9c77881331d560974147830b1eb909761b2825d12524a6c613830516323dc213cc0050752337415182a105163bf474f82791dd90ea61a182a1074e119c0628ea2874f04cc18586da84871a143438f211dd63d14125844d060a0c4418583f31e863d547a083a912864a2c0998ea50db60202099c6810d0e078c0998242849700143408687077a0f8c66e824302661b6a074c44f0d0a1a0412580e911850b1e12c8cdc82230a8c66e40e984960444074844f01ca190c32085f90d0a1a042fe86870c6a254c11f83e303c6076c4f8844d118e0cc40a787f70fe616642cf888f07220e1c419816b080e124412982ff058e0164039825914da00b2125c11101d2113c1258f9907463b0c77280050c7e18d42f5895302963f041d38f59071e0e449318f1d1fa6237c7dd852b041e16f427f8c56874f337414782f51edd0e8e340868703c60514121424b82223b9400286350bd633741d18f59071e0e449318f1d11be3f4c1258fba87470a2c15082a31ede3b0c7e48279877a1f3a138c3b904f10446074811104e20d0e0028cdc8683190c3208953028a0c9c1c4834084e3113c002800f12a605141938343049e0e541c482710dee3ed476182b11f910d0e1fc8fb4859b1bdc1d3411181d20444072844f059a0d0c37e8005074e254c342868107450c9e34085fd0d0e17ac19343a3829e1fcc463434381ca03a408882cd000a0d0c22786850d021e6a1a1d4bb19b90b3622783a3014e254c00282cd0756029c4a985fb0d0a1a042fe86870bd603cc1c58395078e113411f834307ed0b360538953000a1a042fe86870bd60eac1868801028e0b3407943ab8fee1bdc0a783a7809224121d1c44f014e254c0028323028e0e8c1d38349074a0c343e78800874f00143428687089a0efc1d2c82519b90e8e227800506461a04343839703b208fa1a1c6410c860c1c203432380fe3372088c44f0c8619041918111068300fc192c2ef080d04464a981450d021a1c11f86410d0a1a042fe86350bd607b41c68111111d0c8e22786850d020c8c462403f8bf61a142fe8687007d0c8e227833112a50c7e2808f4b1d620aa47d6430f8d0a1a043fc88c685db0a9466e42d58d8e1e22166c395064d03ce3208635111e03ca140c6850d0204463fa88c681d303a40888f3f089e1a143408331118d098e22780050417247460441119e7e03940748151089e1a14340852511860d94320863510e604443f987e70fee3cd44478f371e620e441c988291e4249848294111889e029a079c6850d02230a074cec901d23cdc088844f000a03cc19d40e99d92113c002811101d2498c19d820b1e7d092e10785bd1805082e7968ec90c7e17e431a85eb0ff21fd43fd8f3109b23cd42988f2f0966140c6c440e9800a3c840748f25089e337419d82ed1e460a4479f87f91e61044622780051e4e044456d8419123a2c9a074cf210076113c00283650c8619043428687056609ec4a1925f297a099437186ed0dd23cc479c8f3501d21494793838708ce34ca074c7f10675001600280e91e7d00160028329065a029a074c005065203a20dbc1b71d760a847a841b785461d92006c45911150016002826300190316790828b05463c8c3e78f3080833d6414582a31ede1f3c7e44005801a001402094bb104a1c6403f8069085a0a2204fc7ed12a901fe03f809f1e8a0a94755409f85560a7c752407f9f123d2c1508eb08083003402083431f6901060db807f05be0b5400282cd04d20ab4155829304160c3c0628323041606dc03f82df000a1e7404f8005036e0c7c166807f05be0ab410582d505560a4c1878365001a0314227824b041e0fd4140804107161cb40258a290b7a319a191c30b0e32258c39b87ed1d8503163ad8edb1e320c2c186820f00723bf43cc80c5075609ea187cea91eb61f3c7bd420b871200140db829305560ab403f82d5059a0034213820b1be60c3c1fa828084170e2400281b705260aac156807f05aa0b340068427061e0a041fa8c3b0d0e32cc0fa820a85033ab47cf82811ebd0c3e7548f5b1ef60a061858962841700141ea816d0d0a1a043438e37196638b45d2891723de064c29b8e2b0f0650a471241b780fe0b7c16a800d084e113c1b286850d021a1c7b88ed1014606dc1c483951f0a3e5c40683f5056a250c4a2895902d20d1c20e841f02be199c43a8e3719660eec71641b780fe0b7c76882d51ee20b341348267001a109c22783650bf217ec34286810bfa17ac788824b041e0fd47c2804107163e5c6158c6b18ea319c42386090b7a3e2c66f878314de) (ReplayFast.packedGroup 6 0x2a462c3930e951f522c1cc4a858d7e1b044384a7982ca0d824aad3f112a929c6408883b14cb1af44284a638c2a032497d826294bf1d4c165450f849e094c170450b8a1618842874a55915e2602529c36b2375293e41a88ee947f10ac45f44cb89964ba237ec6fd04e528f63a9878494771bcc9c38736946f1b1c3c24a35917a28be19a8468945303bc29f46cf8d9e5142513c1a327411b3e36086cf0f0927f62b8911493db527444d49e980ea054a4f2c55528c509d637e8274938f040c91c49c3820605424e0c7a70e4926f63808272935f248467749a58952153a4c0c85f111925be2c687ab2621231624e88c492c7041c0164959876a50124a8c83d2181253613382ea8f374b6c44645858b0a1e6a4a2c47723ad24f603480969213159c23b92290d1d240e2a5854f094216b2477c8df0c2e4bca473c24f072d238e2b38b4c91bb24d4a2048d9941607a246bc1a325e914ce30d85830a6507360e68cdc918b139c0778215266e14fa43ac8752361071e0d281c7111224343188988912f46cc87e869f235521d687d869f234d20a63119378904f213c253923e87eb462c1fa91b4904b11c42d98604901f032c068802c8fdb18640c592f0822345448cf811123a11f9e1a787da8fcb1afc363873a8fb706b40b545e98bd217dc0f54073836201ca3e9c3310b1a4c3a3e6c25504a20f1a26bc5ed24d50ece04884d707651e7627084db0dea337a28bc5af0cba26ea25dc8dd0fad021e28b84ba810b021400080868f371eac9be47998f2a226c66c941e8edf0e7c1cb881506c51dae08289a48ecf06c404681e88ecb040c2c393208eb7186c2c186a28eb31d8c64b47558bda1a8a3a8c58b0d4617b42f885490c9a08923a6c65d27c91cbe32d87a28e5b06949dc470d916e4cc2385c60b27dd1b960d593128a43182c29046df84a2270a36dce511cb51ab62b094aa8d1b1bcc9484677808e51fa31fc2a7297117ee32a92f684971bfc12545eb8e26521a2dec66b28ed096e0579496848f091c12d42638c2a098a2d2c61d28e9121e30b84868a732194596453787ca06cca5645258f2a515444c44f18a9a152c25484f0895b01ac26284ac808301041cf450184021a1c43286730ca113fe100822489fb21749ad44fb9176519a26bc6cb0d861cec1df87368967211c50c449788de11cc96144678c2a19a4465445d88e611c42c581030a91107623784710d961b0c30d859d0e6e13621fbc3f720160a74154912e861f164c187440388de1b5436186190b9a232c0c9883a87f3193c44643f7a08e4604147915e877f167c18742eda0060bb44f4912b054240521d9c46f08e2187c26f43aba86e48aa1d4c897074f179410b43a3866611a21a1c0770d190d062cc819e864f100c32843258ad616fa191c86511190c7e2bf819f88de11cc0cf430f88de11c4048861f09b50bb6801902522720a3c8b642b7a786085a140c28106ce0da48a64281a2820dc48db4279893a1994309847702ee17044fe89a9133a26ba131c6690b9909760618c948497172424b415d8e261d5436c40f38c3a2812074c6ab001f1d449534005800a003c66e40c5867a09e204fc6230c6225b203fc62f077501061cb8815107100fe213838480731a0c340813f2905003e0078039007e209438483e1008211940624041800a00e40ae803f808200e401f800f00fe119404f4041807200fc020409f9e42027c79340419eb23b0c1508f98807f003c01f83e10072031423280411f3100fe0078039297610b43e7403b8f4e1e8436c403988ba003e00780051b0d003e01d800f1e7e149401c844f000a0a040798981089e00ec00785251e7e00e401f834305020c3c07985fd0bd60c7c12e80e903d60e3415b400f889e1a043438241000a00e409d824b0076003c2278cdd00fe04dc131427f84aa094c2034279908e0eca124ca37145e293c9498a78848709244f2403b807600e422786810d0e0604121803b007e00e4227800504f204f419d827f1e423c8c79f87f91e620a4466e4279848600e4002827906850ade3218641064909fe321864107060c9213ccf231d461d6414e81371e61090e17a803a81d304f49d9409f85423a8a01dc03b04860d0c01f844f01d20e1c1a483ef013e078c062c0c51e4d027e22786410c6a06dc38c809f1116239a04fc6410d0a1a0431a88c3013e223a0dbc1b7138103a6321864101d1090e01f86430c820e0c074c2ff080d00ee01c800500760114027870919b900ee0028cdd007e0fcc01c844f06ca190c320863f0d0a1a0431a8243118e230c439891d01d209643f687f70842223c4b78387106a4a7c2038279015e1b6c025803a81d30e0c1c7839101d109e63de82591e8a13ec3f68f951f261d0c4774243800a33740aecf6f1f320a2c14a82971eb23b0c1668fc8807f113c34286810d0e1134121803e81d300143208635111e0e743ba8904807f001466e844f00720014320863504f2149401f82f501d20974027890507161bf4447815c81d3113c13c8525007e00e4002813701d109e62278039000a092c0078263026e01fc09d895284c752ec02789050dfa1c04079424b889e092c01c425d84ba098c7a8828d1ecd098e14d82a71e8109767b08fad05223d2a125c14112a508fe027947a83030504120415d889e14e209bc6f711ad03a634286871e423cac226828d077e)))) (q (q (ReplayFast.packedGroup 6 0xf947fc421b843608642f185e50c5e18c49a18544934f139c2ac80ef0cca030c0fa8215134e247c491899711fe4e227dfc4b908f53ef6860837d21553ee60bb93fa9583196c34849a581be2b02083c10713493e9e0fd885d251e1a52710c723249a3e9a70ece210f2a38727aac99d249a3d522eac5631ef227242ea4751845e1d427b4c2031ed11d36305874c8ecf187c3b3468d8fc61a3225ac65909693ede2af94569f6b19f49c74fb38c164e5213cc55704f10d0e1ed83429f63026c0034f4f83f603bc2b1936b293e3d3a7d7c5e111393e7e275875e9f0b07ec391924d10ba0ea2514c795074d18860d58f848bab03bc2b18f9f0d2a189431085d504324cdc5144fad9d0e4c9470249a781de269c2a04faba64a3e5a7d4c5631ef13e9e10c821b0c62177a7d0c57529413e7e2b186931ef227227cec4a309b10e9e92687231132226c31883a691e725cc4bd88f30e4623249fa85de9f370b9c37e82e09f2f2724349478d8f1a1a4a7cac2bf06560b9a7c9c47308de14c208dd04f0236420a7c8c86528653e3e1e884528d771aec4114525913617842924f87921a24b492689cd1f0d3e3690d82fd1ea1269627489a49efb01dc7be4f8b8af24e727c4c8c906de3e1ea2086252579027e30881a3108e1e8c04f862520453e1642390229f034ddc5114f7f80fa28327bec3d503951bfe37f85289ef703bc3724f79933a49340778f77843608642f192f89eeb1ccc39886d89ee716cc9d74f718efa14ba7b6c5790d292c3658689c89ed71de42c885289ed30d543ed48e784aa239a7b3c08d2459160608185811ecb13a42a54f638f06223a7b0c5b70b6a0d8a752c4e91d4a153a7afc4e927693d76341903c9eb7267492686310c5a4d5a7abc48d0b99258e2748584820b04144b14f5581de4d542f185429ea71ee47a844bf80f612fa7a8c4e90af64df27a7c923249a268c4e494650a7d3d3627380ef26ad3d2e24185289e8b050c0a088069e8722344458775107d3d062508ed499af19cc66b4e278ab6389ca524f3fa0764554147917a9e73196c90f81c093c70a0c03945f78bee06c44f14f318656512a796c4a70c093cae0f882148f3b18043ce805509b5371e6e3840f1c313ca63ca8c429e4b05dc2e14e1b9c36372278dc55d0a793bb605f8eec9e33005c014819681c302c40704f1782da061a70dc40f1c353c5646f85d30c2e12da788c6fb19bd3c3e872828b21d93c36185814c849701541254f099872102460c4f038ae61a52780c5ed0a913bfe22890fe91bb4fec944862511b93bf618488009df706cc2264ef9866e500a77bc5cd25f6237a77ad38512f53ae633980d50f063ae2779cfff21ca0a3c87647e783121f9a05bc0b702993bc60d5821a80b3187c0c880589ddf0cac9ef4eed829a055407285510a7d3bae33688b70b421a9a774c83501913b9e0fa817527f53b86101831301fa08144078edf84ce0b8276ec29501013b6e41a88d29d43164c7504ed9906a4102527c671149d3b5e61a855518653b5608193649da71df419b82ea897b12742a984bc80db01b41444ed18df61be44654ecf809a06624d3c9a7124e0852766d44302993b2e0d1920b042925b632c896c8a17265c2854ec98b3e136a3f3c2030fcd3b1e9b3852a9d8b06ac1794ec18b2e098235dc6bb13fd33f667e82189d7f022440781509d7b20dc24585d29d7716640a84eb989d216042974eb18ec636b2756c66b0b2a1a8a6b8c7631ae10de61f183789d5707ec9b54ea98dde0992678d44501b521ee2838cf110f501662448a0b288a4edc02c4ea78aa64da2752c5f30ca13a8e06a852c9d4303540aa47558cd615f43aa88409d3f15f43514e9d8b3a0982736c61d0d45396e24584669c4f4d044e64e158cb21a42706c419081a303a704c415082e102461e4df58c5a141a6e2d0ff1ffe0a848724d59983a102c6e24d518b4222c43544cd5835633526a7c49d1a59352e7d48f8702323bd26a4c84f25d934b607784e71a59212e34184a10b6a212c3024d47941607b2248c6fb0921350619b8b0e9a7f12842c3879c9a7720cc41686d89a0b11dc8e145338942160c30d853309b21bfc682888e9a730bb466e4d358c36160c3504d0d896e343424a4d2d84364cdc6964d338eba13d2697c47500ea345a696c5590a7d26662b584e71331346e3b18b26819318540644d178c3612842c184da9a2709a417144a588e21292688c8b72839343637d82e29a1323ec093450b88ea142a092c8fb0249341e23a8262991b4ad464645338b06128430d93b10a65341637d86f109b133fe3c7937c99fb493c0924cf79fba3f7c34f8fd699eb22c46704cf188ea207c2334cef8b16098266cc77b2421335618e82f29957139c28b4957926e255c1a3479b90be22ac3cd92aa92bb20cc41687ae91ab235449d4889834622248f7836b12b9325e2c39238991f217c455941c991b2234445882b23f1322636286d71075321e02789bc990b1af49c34c7b86f6453a63cc1590511300e36186cb0e6d2f9e8ae91cd051a45fa51bc6bd146d209636586d510a2209239ac6c50d9a1cd25c1c6c30d961cd25a6d3f10e692c6e2b4847723a92c6636286cd0e6d2c5630f8096961f0244a174b0d8e46226a583c05726b92ab603c8ffe9557026c7ff4aa5936e18ca551d00f09212a5e1c78a9580a609ca549c95f0759) (ReplayFast.packedGroup 6 0x45ba27ec4fd21620dac8a244fd86f60da485f4073871a479a006c42700e60f9c27e800d04661164a088de089fb01cc22c8233001a504427e8e2c8ba333a42078d0a89fb103c63544c79d2637842088e2c81c7058c103407380e608cc04883332456079c0d681b10766203c0a69443031e43f2006c073001a08cc04883331d420ecc07181a1035e06b40d881b3101e35040a6815501ca15442c384df098e13f46658cbf1986331c304868f13922674a0f8795086a334227ec1550aa20534072825a89bf195432b865b18ad096e0fa93070d25038e30f80910466038c0f4833301a20534029913482634a946ab40e384663fe41f283e7001a02441998ea10c3e038c098825b09fa3c4437e877709be17cc0ab895517e113f612d8131046602441998ea10c3e003469f8ff907ca0f9c27e859f24f6200426e8309253a0b8a27ec3331d42131e638826b1856316c63088470cae139c2b6879513d90eae41d8c1a84d710d463a425b886610d407186bd04663fe41f283e70122187c0f4800d033a007414481630cb604c436091e706663a8469f816d04d603940a9927b029a154405f91b719a232fc6618c8b1996139c17684fd26b6096c429840684d7196c048861f1a7e08cc0f4816d1ff20f941d5826b03ea02fc0aa85510d2627249268fad1eb608542ee81ab1f9a380a1d5c3e70c3e32fc6618c8b198e139c2aa82ed162217444e4849b272504c61198ff907ce0f94048861f03d2038c36091e70d7e1af41998ea1001a34fc0b686890dee1ccc37886f3033a007401185b702c60a2427a81310756131c798867508b216ea27eccd1196632fc66184e709f909ae79c85d904d519d60aa80bf09ea1a2433a865110e210dc369876715223b5c2088c148da721ac21b86d318e2316c639946f0ec646f2369c65b0dae3a347388e7d23563a2a1d5c61f03d2058c2db83e50c0a1c54a1a85b70d1219d445241318d0a1c243dd8131117e3e647e88fcf0f86354a098c6410c6a223a071c2331ff20f9c048861f03d200341998ea127f209cc07186c9094620fc26f871907ce0f9436491e7033a16dc9f887091e9233b2071c2331ff20f941f380910c3e07a4006819d003a0a240b285b704e60ccc75093f902da0ecc03980e305c604c495a91f90ef61cdc4aa84dd09be15442ff83aa826308cc7fc83e704e60ccc07183b300e6024430f81e9001a06740b18165246a3a849fc80230b6e04c405f816d107a1164369896118351b4e41e89611bbe10cc36b40e384663fe41f3809106663a8430f81e9001a4fe40ce80230b6e058c0b2813107ca007414482731a7e0b5c071859f24f611643694a3998362386639883b882230ea3b3c6d71d1a377c2088e2a8daf182479c8cb31946104466746d38622200a071c0bf046602441998ea10c3e07a400693f902da0ecc34480730e6e0bb426e84df0aa217fc8d892b50756038a244c1f527510eae40e881f0bf63512098c273046602441998ea10c3e003469f83b300e635041758f9b0e6e1d4c26f84f50db21e142ff85f910c22074442865080e70034119809106663a8430f86c50d9a005c0148cdf02620f9c039819d03d101ce048861f0c0201cca1b41318122187c91583ab0c0201ce7648736801b0ccc1198091001a01cc6a0927b017e039409884892456079c7eb81a102da064c3698a5104d628e2244c131066608cc039927b01ca350405f800d07ce0f9421984888da71b5c129824f0d8a0954171877b10763e8a244c6d70da6093c36686c504aa2a248fb8a57148606ac135816d280904c6119800d1d3a2ae2039c00d049e094436686c501220ccc39b82ed14d100361d9823301221fb41998ea109120344065880f094a1d9c51d84870ce204c447080910466203c0d88ff901a2032c252944300e61b7c95a800c952331742aa8c6284d707d413581c09477024411987ed0912203c3b3819301a205b41998ea108662a44a21815324f615442ce8a3b199e328c20d8bd8947728ec7498c6b0836378251dc0bf237231846388c5b147631ca8dcc0bf236f196c0e0835913961a4a8d8cd551a6234f46a98d4d1477198c8d54489846602443f683331a8205348d891b707ce1224a2145d1a53a09cc37b84de8913024430f8489293606442e88a3b286d46de0488233066605343f681e7236b0644a2151b1812208cc199814d0fda19c402c944292ab1c244aa82ec8263024430f84db09be167c09887370e3201ca8d5c4e70aaa1d8c8df8692a08308bc921503ba076410215ac2b524fa49e28d3c1ef03d6019402394a2a2f71bdc13951558b6e16c40ce48d98c32064446c514f902a0d728a0c1af01ee08940a981fd1fcd2a560fd81ab0429260e1ca8a9484871b84121847b130624da87ed0fd226b0c1417050fd80a61bf418282e6a1f7186490150f3906a4aa2869d0d322860dc48dc50d386ce0da48a750ab916a519a841c3911379414e15194b4a08f44d48a48297224d410686990d7055a437281ec3db172540ee81d82a3053e441a81dd0f9054e43ca805c1592631400e42f866d115a222a1d8c84707613f7e196803b0ffd3f5e0d7822924553f4e32b856f0d253f3633d865726e93f2e950924a910f19c442f88868a87058c0cb45418a8615042f093289f8f04043a8822f0c7218f42a48fc58c0208927e1c7ab0b0118be45e940a8a8b)) (q (ReplayFast.packedGroup 6 0xcee3de878b1b0e2ffc56d831d18161d8c19d8874a4ef037c3de8d871b2e302c59380c3039927f66b8891b0cda27f46d7523d8ae24a32561d2d11b2e504406f8ac3164d27f66c384190f7a4b44336878b0c72302c5ff8763223e1a5c4fe8adb222a155c9338c009ae335c460441cd8676073482c4d719236361c6d492551adf10646d74c9d883236aa48dcd8d0866302448d8b92934b1d8c4d2491b8c36281c968844f123635bc64e8759116a35c26b7c61b140e113c6b793cb1ae135be0d18d6f0c36281c968923d117a22d43c58d991d62269291ed2d1021a037c83180c31b2935be30d8a0725a2113c6d98d97116a1aa491e8d710b0636ac4d38d9e9237186c503891b1add35c6968923d28221e2c5918b211a37346c88f4d6f993207d46b789171ae535be30d8a071b5d32560fa810d01be245c6b7927720c622f43c58d7113491d6608680df1936097464a9063117a1e2c3ac9060a557068c4d344bd897a01d477650b181de42c27ebc49d0f2a3f5a315c62b136d4aa62c18d9ea54308ec22788f4938b184c4e2529188ee18340fa817704f227d46ce80c30b162c92845c49d211524e6077855f093a068c49c886a8927124c98b81e6a51f484c6ca504b8186412a6c7cc991ae606ac6c7528ba76e4ffa805c66d0d42281441a888713e23ba40ca88cb047614642ce939699a7334c80540878c1611dc2a9849d010d4a261e99006934b04344d241c18186211c8fd81ab123e24841ac893f03820dac1b983ac80e7205403952818c761d7a874d0e9054e4342935d02120220a2c8024cdb99b6440292bc2331d6d1b8601b86e08f3f1e7c3af4887906a221a928d173054645aa249c055092548f6a048ce10cd223d27dcc1f50c1a3ee2444c847111148c63088f7d834a3df2914c39107d90e76013802b040e3dca1b1c8350ce2061c2e98f15272e0d8c1ce452180fa05dc290499380fa264a7aad46b28e616ea765c239282934267aa8d08839310040e44da183f63b2a5a8c23516a1363e6048b251b1a36740fa8fee9a9f2ca46c78d991a9e3682444c1fb111148860fa93faa34b519c8d289fa875f19c442f83aea43f166c4fd520b8ca2217c91752038c32232a4c5c29d21cd01c6055807091d7262c47580829f1f0c5c7c752018ef60c8a8f5c3d9279d15064938a251246268c07787950a81177e30d858327764df2293ca1d123e21742ef85269eef267c48f8f76a3cf1bbc23e91d5a736091a8d8d1b10e99470e45c941ca37f0f4ca0b4eed893a139c776921ca16306ac42390b0a37b217444c434d90c20d328ddc6730f060c8a8dcc1770b812c3658686aaa36326a44ce8ea6a357068c0fa90229e4b1984792412381861cdc47d8122a28b006c06d51438cc205dc108513d91761a9a894c231140d42463388650896b07d425a44ff835e089c27f506d8ce63a9269fc2370c3a0f9c0c98d3f03cd41961f383a28f3306bc11380f70f323f9a4bdc17b27f501fe286882900fd1d5e3ab84f4920324044bd4fbf9ea20c4490d496d83f625b24c1c6730f064cfa095c4e924361284295812b09b51c0638089828dc31b847df427d8e1e1d2413e4f3f9e7e455c16c906c9e7f0b7416d90648d6b4a6c61392510d6a056a12bc25722520a7479f425784ae0aa479f508b834634b27e5c4e71f9614fa7f4d091211612e47f451358cde12042944789a5661a4237dc8350ce222ec77489fb08ce16ec44581950df61464431849519c21e22649c40f192543f60fa8ec4884701a421150bd835e0892858cfb70429429639490f8a133392c72288211b9917de0d685f6a12f29446c34fbd8c2628ea63dc0770c1a482c04e4363802a0d8a1bfcfbd06fe31ea82bc37d227941561b690d286c305948f3842506c13fe63ba93cc9fdf12742af8fd781de4ef27e7c0890122075c98c4fc78aca3d527d6c6730f0648421dcc22b16a104be01a812f077247927d3c1af045613fa7d1c99d0e463ebc9104a6f8c2229ba74fc66b1d3d3e6e2b686929e9b22f4a044f49917a4f62788c09b1fdd3b5e194846893ef27dc36c4ec9903e400a750c57d1ec923ce17c831110091ed64b988f30f6a1c8c2eb93269c4f06c4046922a85770aec953470d9f4e3e144e446ff8b2a1de445b866d111a16ec386864b0dfd360e307849d1c4d35065058ef69a7f19a45058a6299bf033c06b802c98af109c1654c1d8816361a448c89102b5305660a909d06ea429260ac37306fe44225a8c61d0d5121de43b8c1c95571df42964a9382ae0a24037860495232a4484c90950516425a548ca91041e4152548c20f20b20a2c82b4a6994d20dec1be8369217929a6534836b06fe450a534d0a906da42ba3a2c6e904ca24a4613874502b5294620584191b051ae63e086b8928f204440c839c89ab135439e48f9814a09ec07a88f9128d09f613e8009057128ee1e993e893db1bd439d49558b3a186c35048a5846a1a92435c61316a120ee30f84a5005a023426d47f1821a01e45554799826a1d9e0fe82248ccf03bc7aa8124841b1d8c27386670f2a215433e849d14224d144cf85db132e26ec106850c8e6f267492681f51e991c562c58fc681f706c411380fb04491bf6048861f0cde1204a23859300b2136c0c584a5019a4c6a37bc1eb2706079a378c84715251b5e2ab87988da71fc439e435b876a0d6a33ac28f0542) (q (ReplayFast.packedGroup 6 0x2c942368da90b4a19b411c88bb14a21bec236853f03ea06ac2a8844f11ea185492a89d10b1213846af8d61118a358a270c5a50cda08e445d8a5103561bec236853f24aa113c47a861513a207d4270453f96d6301c5fb83cf24aa16245fe8939180111b62d2844f11ea08e437d866d1176294460481f5035618542d288bb1ad211b42c185bd09c32e4c6c68d95079e05d4488886a88db06ac2d288bb172636741e78939134e202206fcc9904362c846d7866d1b0e1384086823b0c3a25dc06f846d0d42302420a8c1d1ad236044f88865120e3694446881f0ec214fc6ce825d252914fe2a885830b7a36346ca80c30b7d11b6456869f181206ac33f91fb082a248c4938db11ad223fc512884704ba27c4358889b1b3a3694314878f08da126c25089b90c163632236c8410a9a2b0c6ca40df81be22dc23640df9b0e06ac30e866d0d42154406f89d10b7a484c6038d8b1b3607d48fd8415093a03bc7f78923124e359c3c789a3144a27c429f8da30c5a182c3588fb71b5a210c91240df8c3a19b43508da924aa16246ce85511ef226540778f770a6a043406f867f0b4e26045fe8d8903ea199406184e71dc6485a4c0c0ef1de2249c5128923134614d40d5810d093a266429f8a7514ee18b4358879b1a9d25de48e8bf889c336bc10d84e1123a2dac11a8ada89c336bc590821b193225dc0df8d7309c2361c0df823b130230248fd84150816248c49389a3144a26bc34f8a7f14fa35a46d88ee9032a0634423889b28861e3c3ca84f11b3926be336895513f6165c2c589af1b0a35e46bb8a111af526be29c8d68930318546c388ad201626045fb840908822fea4c0c415081611046ae49779b52361c0df8daf1642326445b91a516451fc6229897710d5127e456898088c70c740e6922284372c846d7821b1932118c24f940b1d8222ec270cb231b0d127e2318b931dd636a4091866d1b2a127c6c388bb28ce1a9c6d292911811127e6ca812308c62e4c3098d7303563bac6d483d3093e36c4992934f12e624346ce84530396162c081831513d1127e45694671645118e7758da91ae6048c33680f30c3a52bc6d886a31b2a162c9a78d9c843736bc5908463164a35cc64c866d0c3a1a8c2a892ad0b4a361c0798123035630246d48db103ea105442393250436408c6b489951b3a188c31689f10afa36946ca847701861422236c91d180d118e6d78b2108c622ec09184af086a36c464c846d163a1fc45c7446d98122c940d5884703ea408c42d88590c46048c6d788bb1e7a3cec5038607135e26dc24f846d264a26a4486892528ce13842138b9089c301e498e8a7b10ea3692231c1231b0e138464c8db1164a2e4c6b981a3264a0f4c2314b239ae62e4c60491bf1b49138609184af115a28142f792250f1e1ee46c7448589c2137424284a4964336bc216820a963f1cf4922911c95eb042498546fb84761bec9504ac381ca47f2528c6a713f64a824fec8b713a126962b584772646001a48dc28d23390d36416834c90eb3c948dc86bb8dd61aea404d28f1b191d6632685288d2f4f6c34b46b38b42098234bc1a5067e20222c2c3e526fd0e9e1d386b28a4b1a7c8344463921a21aa19dc1ab12be0ec212ec56504350736391899d0f2a15942924123867636340e68c0925a2118c06f85a51e9a1e2c091825d0b0a10d46cc45858186418c83088b51d6236ca12ec78b16422ca459188b51a35048e2318b2525a2118c06f85a51e9a1e2c0918759085209746cb84131af10976061906110ea1d8c6d74123a5a2118c06f8f4d0b4a18740fa825d07ca06cc29b81ef19ba05b403a81230b0a160c3ad8bff0c6e18e4329885508264b5c9be88430f1e227450e835904221094a4241238d2e364c2ac81228d2f03bc3ca831b0aca34222c2c78b1b2226946cd425d9e9a4b4464a8d751b2e36ac5ff81ab134e4aa20e6cd8d0676361c5e481cd1812097448e861d08324b4406f8b27158616143ad86a31b3e15442cd821b1b55161659392d11b2e030c31c869717fe41742ac85851b3d09766048d87253219b46b741cd9812246c4fe81cd15ea080460e8b1e839b27f4528891b25a2037c6c3891d039a0974100909693fb2474968891b14a22c9406f8d87181636ac64d8d97063a06bc11280c313f9302e20c8d8697ff36ac593923d1b2d29466c3925514a2106421f8c9a93fb0be482c491b93fa4a64336891b1b0d27f694c866d1b0e27f421f8a5097930cec30e8bc9140a24746064bc99b1a0cec5ff8d8721ee361c64e891b9792246c6054c9d9b0e106464d844314a12ffe6c392d1193a2ffc6cc80f30832365a64ecd871f9618e43369277193a2c946bf8da8a1ef303420c8db29aff1674968878b1b5e1d8c88a855724ce367264ecd871f9619b493b863925a2043406f8c9d0b0612842a4937d05fa35fc2b88da89aff417487b80c3063a301a64ec78b193a35fc60089a5934a367a93bd409116236c264ecc9d180d35fe2ac8d7e9f9718743ad92990d4615442cd8da91b3a2c946bfcc091ae303bc18e89a70bc63f2a5e4c43f179127f694c866d1936361c20c8bc88f3b265428644639d3a4b4430e859d282249b4048846303de1e740f3491b881a2fea43acd7f082636aa2a0c0ff0449086e3ca854101de086a19dcd8d1ae24b4430d891b1b0e27f435192430aa2082c19d841924ed) (ReplayFast.packedGroup 6 0x1b2c361823501b22ac42a9844114da1cec08585a104c226b455b410b95962ad436886cb157a1eec3ca8729223503661df841c80572ad4010819f153e28c40158abb148e10fc52c8439151a2acc2aa8a1b139249348fd402b948e28c455980d9155208e40158abd083a155c5588279156e2fec8558ac7041a2b2a015c239117a16847a694671562154c01540d99566042c55e80d90aa6049a06cc0d90b4200ac093cab124aa0ada015ca3108de00640158ab7033205dc862410b94622acc3de841d156209e455b80d997f60ada010c19f153e2ad400c80271456049c518825b148e085455480d9157a159434c80211566036c6b880c314b210ec54683d307de416a010c699156a067c54f812704b608545548a2b1462291c00c802700424b44558809500f216cc52c810b193916ce23985b30da91a6610a8aa9033e2a7c0938a4708e616cc11d86990dab140415b4699824e085411d8a2b156a067c54f825b01b22af452380190da2009c3618ab301b6030c36a861b134e1a6434f89af158e1e1483a49a788de0064238802116511b565238a2b1566030c00c802701b62ad4093825b01b22af42b28a3100422ac404a85a717f903665158a31148e0064013802101b2300455980db15620254061855900f233da10ac021004e0854085819f08522a7a10acab5033e2a7c515825b0daa049c5188a47085229640d181f5042a248c4d189d1134e10ac56549d1945603646008ab313322ac24d3c893148e07d40938a31034628ac12d8ab50da21b2c55e87bb0aca269c3ca8fd7211a274455946d581de10a452c425b833e2a7c12d8a5908762a34515812714622aec55a8563148e196c684425b9456049c5188abb156a158c07781a3148e07d49838a1a824f067c54f8ab50daa049c52c8abb148e196c515856301de096c515856301de291c32d81f50bb206ac3478a8d139210f47ad81ff1595049e55a8a2b0daa29640778021004e042c0cf8a9f0da21b2c30e812714ee29d43358ead20f61a9445187ba94eb187453b8ead14ea2af253bca47145600640138a771565049e51586d514b22ad40778021004e042c0cf8a9f003208dc5548a47024e29d455e80d91566036c06185590832413c53f8ac70d321a7c9004a758f2a110456541278daa296411b8aa9156a0084013810b033e2a7c36886cb024e29d422087ba94eb291c0fa8a2b01de036455984e70ab24ce410c4127948e28ac0778019004e049c06c8ab301b6030c828412781de11bc55e831d0aca35c47e3908d156623ec2c7812715622e0c03a8fe893a3163c55846d5833e10fc54f42b788322b1a0cfcbc9033e10cc52c419f948e2f240cf8abd156a0adc55d865b0ac21a4c95289c9192a2b2a15bc0270056084c1f9820717fe2f240cf8abd156a006423985b30d961a042d28bfb0cda30345188ab70332482c56581770f2a02748518a65047228aa0cfcbff17922ad468d82b71462291c36a8acb10ba0274491924d134627240cf8abb17f619b492a89d11fda29d4559419f8c22286c4f28551033e2aca36ac2b71462084c1f98b21181a2acc64d8aba856f169455d8c1d056e2a342188acb148e217460e81fb0cb61b5455b85af0c122c447a789c914563f341a08ab28dab1b4436a86cb0d8627c46a742b78b4a2aec0fd86d10daa1b2c36181ab056e2adc4f88a471a9f103c8fb4d1b94b210cc5e44d09a73a29b264ec0ef1fc129de06d8a76993718444f289c9192b493421888d1151931ee11c9466983b158c2ad8a2b077e2ac2601c61f08de11c460184d897231a145c84c0d8cda1a045c84bfd80f23f725c8c43717212abe338846f003200ac5fe85cc94eb29d45ae8999155d302e0d18c7a980f22f43524c0188de006423880210c36166c5944bc997922aa25ffcac70826291a5fecbf911952fee23780190056098c2338bf9906a065a5e4c40b148d2e4642f839c971f08bca0540d988de0064239802701b12aae2cc80d51555100e337840296d7186433885cc9653024c26d4b278b221df489a4b25845e3b02591c5a1045e098206cc66b0b2a14a4295877d01b12c8642f86850ce60e72484c60912112996077885d0aca299258ec1fb144d2b6e869905706ea434a561cf81254d29f69b1939094f708cc75a4a7781de412a53ac4e703f619ec28b891f013929964938a251246268c9a94a51834a4e3495349e990ba1e5444c49af90ca26ba4e8c595033d26e630c85cc935f1a1c1008f72930322043c2497783ea4d449c849718c8e1904302496b8c6a18dc9f84949a1fe0a5c87643f98c7a0fe2483c0ef11f6492a467d3b722f5231633888ca907319ac35048098cda1a823a6c9711291072630581c90e991bee4088a6510711a5e0fb861308ee030c0bb89f48c53064c809433f867e44122f3c67b097b154c24e85af0cba11dc46789b50bce265c4c689a3097916fe3be88028a7f0a7c8b744e1879a35a210dc6731eb9048e4238697254d037e6d780df0436138460492b10e2a08bc21f853f0c3a18540918d811b5236746d28b9304f23654a0588bb183914fe0918a0512d636c46d48d9d269e3652270c21b01be36bc604843f09c22474091843711761694a338b251b0236c45c98da5254e06940bb8a1f125a2712270c231123911b64238db084372c846d789770866037e5908daf0436326406f8d730472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f45064889881e22245ec4baf974a2e642078b76810f22e43bd85bb060e1ffc39388030aa210d440f8d1b17362eec04384df0d1e17ec4e489cb249a489c65589a991a22dfc0bb8bd8810f2ebc4d48bb7010e2eca4d4c9a918b12ebe6948baf189e293465c4bbb9a3638ac5ce8e5d1a362e745dd8cc518ca350c1ea922100fa3f6a5cec4df0d1e272492688d1198d2e6e5cd8b9d1846381a5cecc25194e38046cf8b9c9847021c7024b9b984637f45cd8d9f194933062078ca28e271c4c38f8bfa997b200c3898806981b050c7a28713100529ce33888611056222a2a4c4710a92008235bc255181a29ca0aec33911721adc2cc93730ef2057201dc7ab004200ea53ec77b289526a653e89a9249a503c6608cbd010e32e21dbce81076e3a240438e6298b330dc62c8c6482bb057440143b7976a39c462d83b7197d32ae7158c3b14fa2e921dbca7d076e503a62ccc5f17ae31bc0fd809d10ba247c62c867b8cf632aa648c5b1212126ae66e90ff21da2fdc14b89ab22392fde78790fe861335946b68bf71aba4a9464842cb816a0c2452f8ea5059515262c685489d63167c9364ea7816619425d1c17f02ea2e8a729c6191ca53a9640187ff0b3e1f9272ac8bb2815394e3389247251623126d9c6710ba52e560bb8b949b5b4fc439d4dab802651b26d4d03d19b9368e18a8121022a046a2a1cc9d0a86501a501ca0321d2439a501ca03220e0a3486e4a0385220a6c86b43bf877e280a6cfc1a30c2228aa6b8c1eb035a1dba516ca2d2731336e85090a30f7e427a1bac023292109ce1b682731302059c60a427384e60db61b683671ae20dc41ba90d50e02440a1b6d10119b60dac1b6909d0e0244226b8d10106e6426a327c64f0c7a50923eac9f90fa9305660a90d706f6427260ac37106e642524c0c98106fa0dd486b4981a2120dc487147f38ce63d8a139c273182a499400a8d7084e7014c53c86c104e51be617582e108d21be43a987f3130136761f3809a9b3708cc04781e69b3306c47b34d9786a220722c9c5930f0614b26c9cd93054a0aac89c4d93a33a0a848a44d918a8e15243c780e51e562272059c64901c602c4059814c922305dc4888b04941b196c5064d8f93923f4a6c5c1ed03ce06bc1204d8984723b026c2cd85082a102461d4d859836102c6e14d7f881630aa6bdc319062e2d8a6bcc40507ba0f445cf4d77923a2fda6bac467142a03226b8c38b1379357e61594231b711196130846513f510165c48d2107a633ea16ac6bd05a9028e051828f08093546339852e86a70d4c40e4d4f8cda1d6a699c58b2621346e9f086090c1a2efa688cb49222d34261bf8a79159533de008933c975305fc0ba8ba8993b004c97e4a6994d22b2a64dc411183529a60ed8a68992b15cc7bf4c4582f6311237ac6f50de6232a636c015012d151611981b30a89307611586a4981b3c6427e495592aa08ea600c57d09d24cbc9734bff8832037a5fec3e303d91336266931681db0a5c0764bfb92363372172c149027e0b92121c4b904852f2625b870111951fee13483988b5b1fec2d64b9187ba33b25c1c5750af23952594c60b1d652c8659085710ada2d2a590cb470af2394a56dc46f04812b2e82a8ada957b1bcc41f437f86fe0dcc1b88375215d2ade94f8768880b1d24040927d05710c9e2028326848700dc121486988562e42043c65d010d1e7e434879e956b010c8f34ab38c1a46e2558c8b921e529fe37482c89213195c484447f8dde11fa53ec60d1e49274e1bd89d288bb1174010475182021d4211fc2df047d02ee05d8d32892f125c010431f863e0082299c66d0a6529de3418ea491bb184446e46f183561bc253ac0d51da529b63398f6a9477183c7814a318cda344223fc04308fd28ae32d8a7c943744ec1be837b06d246cc85b807323312796029838f18d909c6004800304e247924e8c6e923c91f1e4f389eb184e497c3e3800304c926be8a4829d224d26b66eb8de70ae22cba4d3c295052649aa156c66f1ead0a6614c89a7241a0ab41559014934f0a64808916b055e45ca14cc299134e0a5414b902e934f0a64810829d23390a66149829b0532409248dc9a71236411c149829b2271269e4d39251053e0a9c8b649a7a24e4494156912a92370a2c148891a8f7b1ba4a5b46d5a242445c3e0911e8da31b0496e46c381aa1df42cc8aab1002012c0a74699846a18746a8462b833a00b40d8890a81831984060817d042116ce33688651a2111be33686a71012107630e823a877f17bc91243b39d92401a1a0c2630726119a187c8cb072a1732104cea7133e265c33284e70cf611dc8d885170412142215bc2392821002e423800b23f5096e0b685ca842b0244916420d80ea360a0cfc795108e2272093c7292545042e1e9928681b305dc51d4021833e2a7c010843f14b100ae06a87831f290086523802b004211bc23980d91576165c335852b01aa29fa06cc0d91462196c085924d13925102085c1f523de2a340cf8439153d03660158021033e2a7c55a94af061e2aec558860f0ab6291c32d868f1392493406c8acb145212d455e8341158d03668fd843d151900ae010819f153e00ac21f8a5901b20ecc55840d981b22ad4559819f153e110455d8acb0c1e127433d89e5139227349268439151a06ac423862b23dd03660158ab30042067c54f8ab508de) (ReplayFast.packedGroup 6 0x21fc02986c9107e038409681b719b904b63f686cd0d9601b40aa814d0fbe46d426b860306161c92070c61903be3502036c6190b625114070405380da22e4011833904662afc05a877b28d61f7c029408999d233942b38ce680a708cc19c88f300a60542036c0b510fe22143bd802324ae0ce445c8233157e51ac3b68775007e0f94402858d004201b41298c5701761b6400d80b90b6a0a24163865080db22e419c88050046495c1f280b50ef608cc55f946b025a01b4144808900a60532096c313026a34e205ac02324ae0f9445c8233067216ec05a88070ffe1634096826f0c6a18dc12482a303a608b2151c8a704eb20444284249917216ec19c802304662afc05a87ff190e0922137c339004622e41198abf24ae0f9405a88070b1a04b43ff85bb111a2954323864110c2214418881d3029a321c19c88b9016a1ffc0118233100e1634446925707ca04b452a83110c8e1904430885103a60534124c30727fa014a0e9c1e51f9d04b645c87a70ffd02d645c85bb007e008c92b83e504660ce40138abf0b4a45a496c873b0d961b34a0087170ce218641d788cf064622348a7897103a606bc77b85cd00a2500c27e8308807f009c19c88b90b324dcc3bc8cbd0ce61cec4f686f32491009e011833904662c3c01380d511722afc2cf854526e6051c4d54027804608cc19c800d1d61008e19c802700464ff4127877b05ce034445c85bb007e050c606812d100602d44de87a11a7504461b38373217d00fe19c802700464ff445c877b0b760b9c06890830745009e45c803f004e013c0888ff91209044613a93ff0b75009e45c8027007e014e19c8cdd022209248d78291055245bc029902684930ce415182a105164124029918282230ce48b0913b055e0a5c806913100a704fc1868804807f22e4216802700a60ce4088803f19ba092422b8bf68493337419c824900d25234144859f0709092619c84571b89044619c846917f60c3466e88050b3e4b841659161201a0abc89d403f807e0ce402988b9004e4dcc216824904de0fb40888cdd207a13846ad426f94e614e41b14249889e23d466e90e5223a0a8c87f403f8672014c013842d11721ffc403858d004216ec124844f11ea00fc23442498b7619c44188835111a1adc40983ed0e2508b6188814c82bb17b42f78724826f219420340b588e61522029c8b91eaa3fe448280530092498c19c802726e602d4227813708d2293c47a4137889e0e446d988f51e1902d645c8339004e3d547fc890500a60124931844f19ba0a641c88db311ea252488e402791720ce401380b5026e08b41279169089e21cc06f88f514e609240ae826f059a45a43f28a4e859b19c47aa89e524c60e442e94137859a04dc0aa40b5885a0ce445c8cdd016a115c19c842d1172337417f82cb0f9e11c48cf828b22f111c6146853e85ff454489d82ab052640343e7913085970b2c81b829f204d0b2e152939e828f1c643e7806d02a502d65fb87cf1b89021e23884730a8e008201fc44f07da337441a88f5061a2fda013c8b90fde16ec2cf842d0672009c2349229117245a439d8cdd0e322fda013c3390fde22e42dd858d004216848b4842d089e08b40a388f50ce220d4191888d14aa0c2413786b714364ad438c83ed19ba36a44d39178804722e422780870046009c01f947d064500fe01380871111009e0118087067222e40138ff90b7620b421382cb141a200c3ff859f05fd009e1db8eb6804700fc40e80870eda1dd4013842d0472315c0098023084e02d40cc85fb120a1dba444c44f11ea02d621680b507da02d445c88350b76207622b803e816b22e4338808714e631ec01380b5085a17ec7fc883511de2a3c3f2c195120917ee6b28d7d081e301217fc7e518ae222400d801305fd0e163d387311009009e043802717250bfe19c8151029a167c04c40b5867222e47c885990ef2496c401925d19ad009e0138087181100fe45c833908d2021c3b6803f18ae02d40a8859f1039009e04385fb0672109c1c28a5f016a009c17f845702a10bfe04385fb084e297c009801b0b3e02642fd8027010e109c52f80b5070a0ce422b814c804f17ec0438339117211a417f80270fde051c14c8cdc804f17ec213808711720ce4183846914be006c05a802700260e14227814f100a1db412980991eea29cc47a481d98ae00fc22b801b002602d404c814c86a321941a8882d128e20722fdc5fb067222e44d48d9e8bf717ec45c8689010e19c419185bb14aa10cc41a8c93061117ee45c85bb0bf610cc66345fb867222e440f81770bf626a62a88307100522260578c56810f0afc043465d8cba2ca2043c433010d0ede21683ec810f021c45c877b0b76207c216833911120fb45cd8ff9105a0e4453a8a0d10061ffc2a885a10b3e16343938d1b076e137c34789cb244e32ac26f868f139249345ce89a90bf52e6e043888911721dec2dd881f085a0ce41f68ff9105a0e4453a8a0d10061ffc2a8859f0b1a1c9c2d08b9a941b094c01d4889810e22e43bd85bb085a20d41f6408791721dec2dd842d067211a411c822d086a0c1c40187ff0aa2050c0a385990b3e1634a0180870ce220d446786071abe22245df8a0d18d62ebe2078de0941b342c6e08c3719620f347734889975e22247128d0f1c46195c7bf4889a92a2834207888918e928366768c1b1ba6)) (q (ReplayFast.packedGroup 6 0x48943b98d6a8df3102c71644ad8ab212b228ec5110a3a194236bc2e303ae0b9a367c2e3190e0b9a362c7b900421eba35bd26114fd1aa62cb88388217069408545498b2a3dc2111c54904461a3e2f884191d1a17bc2d98da48cc7200434f87fe8c6f211c36b463589d23d443d887b710961b643b88f4a8c4f34ec44745f18be23a2a301c95527ad17c62a485f1081610fc71545f18a9217c466381f523de49344b992971a89088e5de85f10a923a24355840b139238ac92691fb044517c62f885fb8872381a2f8c5490bdf102c71545d383ea33522a4c3631c8913be277875e8a8f06ac8fd884712ee24841b5837312811516a2e82e2831f063c6cd454393324cdc75545418466419229fc16d034625da29bc7770e66201a270c8730b66037a26fc011228912b6061866509ce1cdc3ce44738f6e23321b1c42706c511c647f812888db0f6c98243d9925a3df21e2ca651d550d8e1b18e2a8787104c06f4363886a3a3c2168433198e24947034323a74a3db2188cf8513923db42ec85d725e90c261618f9e85ff196c9e8404b8efa166419b8aab01aa089c02582e685130a2417f8308809705540a8804b1df90bfe21a828908660bfa187c57915850c2e3c688d08613102c72242ff9d1e4a9466342cd8ce61e0c52a428998ce38ac14482228547035c4a64289887239c42138e450546110470391fb249a27245608e8f0bae183c9d38e5f0f1e3d4473e85d505110b2e555929d14e90b1e06b8ede85471064746429f882a377a144cb5d0056369213ac0d51f29034e06680d284df146c17541bd87a618440de408190b20a544ab8080844710fc66341bd816e114c3118ef4827f08bc50485a10c7a1aa42f8854081931eac2ef4053844e014a05bc6b107a64ada059c66d2279006e11c8e9d0c2a19a46c4801b015b0b34151401b865e006a037c2912021006e11c8e9d0cd23fb4a338d8909f6185400d8a0b288a01bc22c80ac80df0bac03782e0815b1cf466e92451b264094817829f201101be7688a3c803708e474e8d8914c6006c3348fed0e7a0b1c85584fb04c210b4037813f294e0264034806b247e09d45388a3707260bac5fd406f885a08e474e8d8914c6006c3348fed058e09bc130858b215613ec30a85b10d0202cc1c9882f106e109c03780b70f1652a43c292850ea61be405680e304460c4a05bc6810b6208e474e8615215609842c582c71b12298c216801b09f619a47f6826f016620bc1c9806f0e7a02dc5fd406f859610cc03781bc816f08e474e8d8914c6006c27d90ab0cd23fb4137842d0166109c41782e31b1208e4130858b017642ac27d86690b621a04161843310e23a9a059c73d0c2a16c43408c8514e22a4c1768cec803719a411c90ab04c2162c6c484fb1d3a16c434080c91aea1afc00d8289084a2a1421780b30ca213d405880b685130324144818d0c2a08e4130858b215619a47f68d891d3a35d435e86bf0f761b1436088cb00aa1174a3385b10d0221445499443062602ec1938459151d0a2630a86691b1208e474e8d751da21b0435f88cb019201547f682c704de09842c58551215613ec2d886810a8621c47988288803708e4130858b215619a46c48e9d1aea1af435f86150d82232c0648055058e13ec34094a7013212b491f801b003a214427a842f0b621094542948085cb0f0c1e28cd2859b12dc18742899ac2359c6b68daf0512358a165ccd302b22142163c23904c219a47f690ab1d3a13ec6c48d3f04de162c16583e51bd609842a88de7059a0b1c6eb42cd9bb237546ee934f1b750b2e11c8e9d0c2a19a46c48d3f05463fb427d82cb04de0b34675832f20750b3611c8e9d1b1209bc69f8dd704723a7427d8d89215609842c5826f1a7e37ac2a88de9058f0a246ed426f858e19a47f6826f083631c2163c2c7047242ac137841b18e90b2e334861523fe1bd46ba42c7858e362411c82610aa209bc144841b18b50b1e137823904c2162c20d8c60855f4d14313934685131e5442a86630ec6139c7d18995142621ea137c26f047213ec13085511d3a399c3348fed1d2e162c74290ab1d36362473c8a11134226445e18d550c2601f4093426f847213ec3348fed1d2e42ac74d8d891cf209842c58e851d3a399c1b2828904de117430a934f1c220f9429b81b30b0a2f244858daf05820b92151d3b7179226f478a42898d8a32246ba426f8c2a1b3c7688d7483d3187411581af03d109263358f5c845b475423f41e584c6146c4fd414d83a605320ebc04f22f5074e7068d58836f2ea46228b6e829b36fc6e784131821051e2b394a0816b02d401f413582a601140a8410189be1a4205ac3d907ae2e22036c6110f11014e080858d0a9627743268fc4807f2e645c88dcc804f18f420340239172008c1198339016a014c3f7814d02aa495c1f28147004e1dd439d877b157e51ac01f83c90b4a337438481350eea1dec442887f00da50020a6c0530046495c01380b50eea1cec38b86c925b200fc19c88b904662afc04781df03ae07944b589711dee3d0a029c053117202d43bd802324ae0ce41198abf28d6169401383c907ca00fc09acd951ad235cc6c68da70cae2584219860f0ace0cf464c868f035627244ad83ad086a11b2096cca30356306c6e98de11946183c5154053816a1dec0119257067222e41198abf28d61dd401f8027110a) (q (ReplayFast.packedGroup 6 0x8562228df283532dfc06c8ca88343168477586a3246e333a079d34f1c45036620c80d8814303cc0258bff081638dc20c8e9b0b663a640508cd10cda06845e281a916ce0c740fa84391c263b141e88d5683534a6473482351d320cac6ab873d034f0c6485241a181e646fc21c8e1281e31eac1a340a181e6102c21f8e36811f08bc21d83eb2139012e0258d85009611ac20a8de10c1210fc21c807f9b721cbc6514061882a37aa025c40b00c23604025840108d647cc4e589971392493420c866104d21e5c659878907760e9c7109391174a18b442d88590f1e03940d081a9034e01fc0478fa91c5248147af8e231c4a11dc126408f865a0f8c072878f06ca16e459b808f0d860d2c0c48e250736085440e408f865a03943c78a99153a2a7c54d85b9166e1b0c71280f11c5202842c689dd02da13c4047936080ff012c030840b08d610043c48ba507c647cc4e4924d19664e440d08e2101ca0e9c3c786610f2e0eec42c885b10a618b46c08a99153a1ebc4e5899708320d94079844f118e38cca138a290f26389471486bb0ada05b4107807f0a121d8423b888d1c4618e410a890284d31114025414399324a4c5c940618872012e200846b23e627544be89cb132e2724391899d0c12102c03087751be636045d288470e5e226c659878f028619840258b3700a73e3c687404b865a2a7c54d85b90096089c07f80532466389493d8e290aa21e6471184771dd9050e030840b080237cc8f989d512fa38cc94b8d0e80c301841e4875f08d610043fd886523e627544be843f057e114c18a81430ef629f41c88383242218f409b414388d610043fd91f313aa25f430480f3089e231ca1381ff0e5e050c0ad41ff90a2383a0a1c60908321cbc3ea406189121d7c23584010ff621948f989d512fa27249268609089e10fc15f80610ef60cb4420942b017e050c120815b074e4e4479c878f034205b40f381eb12962c520adcca916023e3c6454143865a0afc3fd877b05c6093ca1580bf087e1f9c8f989cb06b22724391924d0c1210641b2802b0196050c0fa83a70e5e38840ff93911e721e3c5468a8b150e380c072885b10b206a40d3816d1fce03c49b089dd1c09050e065832d057e0b8c134824f017e21043f3866114b232a407e880f1fce211c35881b1113618c43c78211062605b436f821503ce1cec0a1880080c311ac20087fb01e6113c46394270e16090488590f11dfe0bec17a82f9224243b483e87490e1e01840ad889112860f4446d470ba3e62724391924d0c120434195887503ea0e9c3978e2103fe4e4444a8e0f0352506c47c870b19f521d620c8ca90fab1f546654489887e12223afc46b08021d7c3fdc60908321ebc708872f087e333a3b6c8330ff510062058e2d087210fc7058cc923f649344b9840116c210e47058f8f1a9910062058e2d1b4e10e4705843f199247ec490893f0eda2efc3f381ab08d6211c15f8ab915760cac07e8d4d07a20ec413b84008f2f07d40fb8cb281b3102c06c446b81e611ac20584391c6d11ae0798e951c26102c71b91f3139249348fd843f19a103c68f989cb132e19842aa879701e21aec0be820f137e11e490e440186261e3c9d340fd81fa510c40782671ddd09d63be8274849b030c8f6415f8ad601eca3c40d98cfa18342d79289034a03641e9884708022434487892d136a11ac375895b0e46489c1d8824d02be0eb2420c2bf04ce0b8a406c847274d170606a898282bf1c440af40f590a62622050d1f31396489c30486611e7213cc2e080a10dd603d441189d711ed1f568f989d512fa272c4cb89c90e46105433088470d624a5c44d941b0c5a216c42c8a49149632043c78793190615b435d8103041e325c284847718fd1d1e4238795274d18ce3358c0089c715c4305807b0e5211dca3c88fd098107362b28795039a1f521a3c57d1081057e406860d0cfa19842d788751046216c4ff889d09c61d1c1a3815f0c65232e0848f648d7747cc4e592270c1213cc35d85c0914f4cb4951400f801e47ca444c67b143920e62cb8ea281b3183406c470b8632461a079c0f308823612256c43f1b090e762098cce82171ca438540f3888e042c41c887b01e608ac11a844110be1a14336839d115a102c5ff9003111a2a6c6598b37284e20cc41687610e12389425693991c51221639484c090f711043d7487188323842428c31919f5212e94b8d549073102c22586611072182434889c9249a110465991fb1be520e62208e2c903b207c4848e2290271064227891d1b5d204621f86f88fbf10643ef410b888e042a3d7c4190f5d201618e8d7b1aa51fbe2dc8873104225423f2c4151b711f7e20a8de88217042c2208776876710645e1410b821611041d947cf8832333a1d9c4190f5e0ecc3ddc40b1be50ece1e983b28f73333c8df8e108edb1db470547af881638d23bac7af034a0f4c3ba47af9afe37ca3cec4151bc11e3620a8ca28f1710545cc47898f121e12085c44702151e2620592931c591e162058cb28eef102c5d24775a50e1be2085c10b09111dce749877197864a4c667476da37e3322244c5b91a3612240bb93e30eda48849438cc889132efc5bf8489173d1db61e98e0b252632a23afc44f1239042e2238443021510063308b0508022aca3a9c1771731042e2058df3174a042c71647179d261c4e2098e2c8e13) (ReplayFast.packedGroup 6 0x12c1118ab91576020420c8e9311560eba047c04b0be2105420c8de713e23a5a040c473009617c404081a91d223a6423d8ccb096a3a5c4f8808e8353020402585f10352142c6c28439035114ce2b0856d1976330c4c78cbe8a1727c427fc4390f5d06a6040804b0be206a425ecd8513e21eba0d4c47b089e11cc46381a90f3a018432d84150fbe36e46518d691f5646ec2b68dd6835311ec2398081009617c44f884890cb6012c2f889f10832333c74d8e110f6a06a2256cca9096a3842244ce951c16332450b8e9288f712b4040804b0be227c422e4479835e089c8fa44738882012c2f8808110f60e9e4f88d84811f10546f3408181021ddc1d392930102023c3c243a78df202062278441118e023c1d380810f16023c220844f118e0e9c04083b3a5261e32040c04b0be214e41d9836507e610e49498ca9010233421d3c441074d11ae35589c9249a4f8c8f58ca323f636e2200c4011be5085620c8e9a811f12b4408808f089e117402585f1118e14e4235840b0a720852235c3650816100222ec43f0f5d10065d280811c6d0fae8fc8ed8811f023c22184490f75023e1f5885f009617c441a84431022102c76c8e33174a36043b08783011e1aac712816d041e272c2b6850b1b650fae22187ae875b120429643a7809617c422788c70832105474985391bc10e0e2078ce884934ad451841c3a71608141244183846a33ba02fc103062500c68fd891f06b207d4310862304222034490892d07a643f419d81c300be3b740188182855b0afc367424d86320f74179416f883605ba0decfe71d9906860c882ac82df36dc50b8de481e715fc40040d990de27da060d45313d1020635589cd125a2724391895b0c22211c1e981a5037a023c1d886b1161a0eb40e5816f010102866fb840f1b79023e1e9867880a716845a8404b80a6361420a8053009610e46dc404b8096023c02980a1083237a45ff85b31bce0c7487e83d119d902860298d8500a610fc3c6405d90e60c7406f843f0b66332a029c0f30096023c0508bff01b216e402e80c100a61eec0d0840b049a38cc1969255116e1bfc7118aa3234611dc712424d953e2a6c1a681b307c6012c33681f50c3a16e412e8e29049a3894061857119fa039468784e31c46486490a87b70f62192c8fc8626849b19b43c1857d271618d4973863301ae033c975876c8343036402e80c10096023c02987bb07c616e40d09255116e1bfc551840b08a2388c6828e2483430c740ad405381e6023c050805d264a24944b9805281831ebc02ec0f30096023c0508bff03ea16e421c83830cda21942d983a700ba2a245468e0f04ba381467d80c11c06030c2b884e319fa37fc07285331a6a486434685eb242103067d681a1106620b4239405d874e1984079804b011e02845ff83830b6607d42dc8847101a4c940d590fd0f1e25cc47d8915132a408c1e880c10c5a216c42c8d5314d6299c1268793034234c40618571207e51e48fe850908f205cc02e80e7137d0e9e025808f17fe0e0c2d9810d10090e0e079808f0142106421c8e11264a0d2e4b98f8f1aa903ce0798785088a1eec050804b01b21874115808f06961ebc33692ad0d46102c7198d0f07a2118c714857d1a9e38942718e2286970364025822b0c3a023c18e87af255a056e2058e3281e710e4025843f0832333c047810d014219842dc8ca9108e03cc2d98ccb063a322c0ad83d112e625d44bc84630e46265c47f8cc30d62226c316878f034232fc061857109c61424a3c8d2f197506867d687831ea220cc31940f397fe012a06cc36501b203cc0d0877684d319ac2a441a186ca0364079804b011e10645ff8bc30b662f04227831d08722e7c6bc90fc81e702840fa808f0cc205dc39081a3281e10644bb891f12420d64913892d01822acc4e286eb08f6261c9298823101621148d540d981e603643dd840b088a32ca06cc0f306ca028406c877681e70d9421c80f3087e32a2079c0a101b210fc5bf408f81e6023c0bfc415165d023e07980a100961984047861d295e08d40bf841508322ffc6c28dd71bd216cc3368de725321a8c6e985510b1611dc6ed8a290f2a2654a2d91b082ff012ca5780a1082a10645ff8d851bae328c6f485b30e2a10ec27f8de71bb636e40728636811f03cc02585b9089e066c0bf84151b0a2e640478ca3016a3ee2047c43b23e2023a0bfc17f0ea503ce079804b17fe102c59b841916ca16cc5b180a1087e10e45808b33264a25cc94b8b1681e7012c5ff841908160cac07981a10c3a08d413487af0cda4ab494c8e331a1e1cf40d38e2284d3012c11a861d014210e415f82690b4216cc3518e111aaa18ec31e83d1080e0cf437842698872012c11a832b04d207fc67d8e111c1e19b494c873d214a37fa134c04b046a52bc30e80a10cfa211c4069325035625cc0d4866d25321a8c2c5824d1cee3a0c732860b097909363ca92971a7906a64258e968343102c20c804b17fe03cc0d08ba51f720f7468741a18426012c21c81a10b661ee45e141a18872113c0d08b9f1af23ee20d0c0a106ca03649928bc112e64a5c5c440f38142012c0d4861d046a068411a94af06561174126843f088a03fc38a8a9b1c6638946f991411c521674079424d846a0cac6678ccb0cda322c94c83190e7a490487c41a986ca093421f8439035109365d28cb301b2)))) (q (q (ReplayFast.packedGroup 6 0x22c2058bff1b0a38cc5d28e370f060c7405b88531db1022e02e808f0f75018603f83a70c2a113c225829e80bb0184220805f0062043403f841501f610fc045805d13e2375c4d68deb1946199406181f503564c943108977132a18b40b68d070a110176045805f00fe10fc07d841500c211044328031021a19a4227823b27e6056c41a8ee91db2119c0b681950ec24e5c3ad817f00ba25dc73b8e6f063a073202ec05d19960734661417f99a239ec74c8bc525563a1a0adc031011e113c6f3878d23e2174a045c05f087e03ec20a808f1b7232a44f881fe80c301fc02f861513fa110443286690b62023c20a8bff0f0610fc24b8ed9194601846dc8a81011613a42be81c3091a14a202fc45d00bd050e41b8e5a80bf017c0188419199e47ec926834a8183285c1d9405f811e21c2018c05f0062102c21f8b3680bf017c03f8615006208bc502866920821d445918b25087e023c060815b081638947148e23269e38da060ce0f1c0638146ff8e13018237ca02fc45d006301fc227803100be050c4f8818d02fd017e018808f00fe017c0c1818d16662c045b28a1716cd063611a86b28307017c018807f0d3211045b28413166d017e018808f00fe113c8d288b10fbe10645ff87af1c22333c5628ac716ca0ebc74d832b057e20340fa86210de20cec3c78853067a09dc7708406806301fc30a808f04ae100401889f1042a017c0bf8183046a281403087e501171054a0c880c80bf27c403f86690c2a023c5808ca91996060c11a92991986281465d934f00c100c6200825700fe023c227840b082a00c459b8b2f16ae2ccc580823b10ca110441a866523f607d41308ed916ce119c48f85510ec2188423a89971be900c603f825708022ffc2058615155e19a4227832b00be20d477481a908ce05b40ca818d08f207d40ff91fb123e24849268359125a25cc1798211017e143ca21808b174a38dc7198fbd252e00c2045c32b0a1e0afc686859d1dde0e2409b814f01160812179c1f50c4619943108e7a83ff07d4047844f173e4f8c6bc81ff05e511e623a832b011e01fc65f8a571952332c6688cb30cca510c4238865057e4844686876108f2330c64b92670f6e19348fc84071032365a23cc55709ce506c4cd850680bf01fc5ff832b082a023c22791f10f1a36146dc8de7057e47ec4938a2508820184423833b101a506c13b878f00be376a200c479080201fc334844f114a21ec4604479811e10647088ccf1d2e0ebc87e83191aa9095e03f825708f252bc4f8817e88f3095c03f8615011e113c14f847916662c045b1823b16ce203474f879516b511e603f88130f06165c01580d51aa2192c76c8d8484af1ebc12b840188322d9212bc44f00fe185435484411181023e047804b0d1e01fa047c4450872023a0d3c257000d023e047807f0c2a113c3d7844713fa069c2058e3319662cdc71b825d1c523a7c1d3823a83e307c44f441a780fe023c30a87af13fa111ca5785970d52102c7198cb3174a38dc0d193911246249c4d18a251b021e0c75c80d51c524b7c6a887952836388c27285e11e35023e2228439011e224c0d3408f897a023c200878500fe113c11d94671182102c6c28b371c4a2e9429f8ee8880310e4200446b83163da2200c0fb0f5d09363ca84bb1421069e20584471c6d023e200807f0cd2093411a9299257e1cf420a8bff011e33b46e9832b034d093621c824c816b113c05a424d8eee1e143cb84010346102c719824d1a1d100603f85a113f622dc27f43b3882638da14fca05115a1aa411d41a9906a119c77481950cda22b44438603272d050e45b91a481f701fc45b8bff0b661dec6c288350b7501c6196807080ff01fc02580fb0bdd04063bc8591076644d207dc07f02860e9c03f87ae81ef183c71140818d06213c796407f88720a7c21f808102021e743f2817f082a196c651807f101a3eac2ea860f0f1e15bc6ed8dd31ea20852040c1010fca03dc080879d0cb60a7c0d48143010203ec3d18fab082a183c5408dd31e821bf46ed8555042903ee080878c81ef0a7c449814303521864080844f0d0e06bc100822701ee11e441280fb2936062c016841515010ece2769447090216440c5883a853f04042208060842b10546eb41a98202012c14f41018286113c21f8215112604044f881930352090495f84890cb612b43e784b50f463eac5b2860f0ade0ecc73341a9887208544498143020227c421f87e70102122432d84ad035209d420084b50f4620347d58ac7158a39e4307878f0aa203f42aa8e6724723a12200c14313e21f3a080c215087e02040258e89198e0a2432d85fb264a04021d9d4471cf108560a183b313e2110410a43b3887e02040258e89198e3a3c144865b087a381c8fd924d0203272427b81010d263f4c307855516ba397c7a08e7c8353050c4f88d6e828702040d4840102862efc5bf8bc50cb612d49d18771174a1e2c02582230ce220d4908877b1725050e0a1840107664a4c3c243b38df2050e200814307661e740a1c4010096088c040846b252610640a18ccf0ef6219476c446b8096088c04084191d2619c42354401888a1002239c40f1bd510060d4843f08021be2235c83524221dec6d344018816105420041a9888e06a21d7cbc307a638420d4c1a90096088c040844b082a10643b888ab10be2cb42358b988353) (ReplayFast.packedGroup 6 0x32a243ac38d070e3662093c07b024d21c603d888490df10fc42dc25b086600c470f48599656106c5a148498ace516212dc4330062216412d84450866196c0188e451bf218242c68848896f00c442c425b8866096c4f884b69093112c7264309909a21248fc885f284e1fcc44f830890b3103c6e645458a8a0baa428c8b9145d212e2098845881e37a2420ce351077106c6e14837a54e3a6a396c0311075096e41b8611086600c435589cd125a210412d840f0e5a10fc6f64841886610ec018825b1077103c70f425b84b600c46e648378866096c0188b97081e10fc5d048258f0616ea3eec031096e387a019c03100651f4e0188e17082638ea2e5c031107637b212dc43f086600c470f8837104a217c3ee84450fa610cc2e588350fe600c46fc83ef1a42096c52745cb806237e411181770b9520ee2098dfa906f111421987dd006239340748df8904b10cc25bc4130f61102e25b840a904700c45d0841317591f7621980311755172e2e58d208fa700c42198d868ebf1f74689803a863f1f4c59b429788263552076c29701d9040618f81008b7f0cdc2df46b587ba1d7a354c28f0d51161e2c386b48c63043431840ad8cd202b23e3c6e90f8d123e418848e8eb308ac3ac481d93e2394a31ac57b0c6918ae315819686f30de46b8424d8aae0932080c1a10201138e18d84e284e70d9413943d180620f42409ce3708263a6a3e9cd0f246237ca007cc7518ce003c615448f891e36ca2c6d2cf254d14ee305853a8953249470541358b1a3b5408187d3026a12a404c453b8356211c2d7867d0a764bfa3fdca171be11ed695387fa8a7706ac2d781fb0c1612744db8aa5124214ec54a43a992e61ed492687230c4a188c1d448119c9e00c463b480b987620166f98a1719651fee65492a518551fbe64c92a518111f9630783228b7f16642df47dfa3e63e8439047d58b5e197c4dd47cf832619bc75e43d198560f445f847bd8f7a16cc03d8b708f9b283c24888068f7b06fc03b85b28f77215442e8c3c836f16e40188177036d179624e89991a5a268c2f28a2126011ee60fd8c2e8f6f088c63347b198e600c472547af98c600c4721479d996e00c45ed45bd8b7a48ea2c9c593188d0dde58e924f06ed1e663e689cf03751e4e4928bd88f1b126c2c58d908f1737e450b8e4c838b18340bb81c48f13240409443778aca0dda3c2c32b2886054a3bccb3500622b823bbcafd00622b5a3bacb3900622b92278c1fb09e11d9e33e8a508ebf0f546fc475b83ea32ba3acc61d26b1072603e81c88ea7306c6398b7702f61fba283cc7518b63144630850723611d468208e39088a0abc6fc41f183e2027239dc70f18691cde0188b768e43388ca238e2a8e1f15947bc470b89da033c1344709887230ea380c67d108e4cec4ec46f98232047c7ea411d823a4132375cff71316441a36ecb411c7215ac71e46db8db601dc03d8bb08db72d3c03e8ad48d87314403e8b768d77392435cc03118e11ad636d8e611ce6154c73f46b39c8e1abe0188c6a8b0f39442c341b5836a1d9a2fbc7810e11015e841805707221c042fb46ad90be509a16cc2d9278d1aa635a89290f791a665758031167d019e0338a0081db4a0c076468f809226f231ec63d0eb11a3631d8878836f06dc5cb46379a3e00c45f74633827a011449e46318aee2c82317ca8f06b9189e05a83db175502b630a80ac8a17142c5e346038cde1bd20ddc1bb078d17f61a385bd8bda16f22fdc04f00ae14c22fbd49316d60fc213ecc2704f9134e269852c80030a2c37486b913ce27ac94d925f0dba00044e845ef83be52322f5c3030ffd174e2e985e78ade2e0a2e9c5d30ada238a2e9cb550ae62d1a2d9cad916d201e45f2459d8c16179a2c9cf291895161e3568e590ad239aa2a4c56916a514fe4b781030f56277431c85ed24b114f65698ba700f62e12285cad916d22fa449c8be48a132f4c5e8847717a9141e638879518c113fe4928c2a89cf11dc72244bb89ce1e542ab84ba89e3217433d8a1d13d112f67c28cb4896b187425a44bb8cfa26ec4cf8a1d1f5e14f225ac1af258d12b614a913081a7033448581ad0362034a24bc33701aa3aea0afc31b02bd12363948ffa89131224584807d1671122603c80771a2911ee70e8e1888f305dc1b1446f917a338222ec85510ae38da157c55d0c26211c3ca849d055d106616182e8882b222495342ad8ef60ab466c4309861234ea205d39705d510067fb90e7051e435a1dfc6610cca39c21d9c8b70b1211ba1d7d1d726e241ca0a9cebf02a5022e0458eac874f08ac30e866b1d5a230460e4389a56a0faa097c28f025d021e04384f083a738240e9434b81aa164a179c44f1af10a7e3e286ae84af156439b4237846e301a0c7c3e7031d085645683be841308e472a41ff8cc22aca0e6c2390c5d06a63719052834318640d041958c1a25ea0c6c5fd0bed060e2a9820882ff0cdc361412b8b0e04aa0adc68320d903ee334861505d60b8c0578cf0811f03bc67e408b865a1df4331407f80f2157c0034061909e4d22025c1b317f900c6025807f00621a3a02fc8491105017655b89328063017402f83a700be03ec030805d00be00c4047807f081636146f98e251c662e9441a8ee9018615c418e83d308ce05b42298475265625d2030c05f00ba0e9c018805f00ba018403f861513fa)) (q (ReplayFast.packedGroup 6 0x3c03685a511760fb421780f707f622ec2d283ed085e19b41e4840f17322cbc6f38deb194602740d1892114ca24b46ed886b1a6a374a07bc7971b862cdc5d28cb302ea11b4486890f249a0d64513930d207e38a407285bd1c4901b6007843504da109c1e4806d11721dec01285bb01ee04041f2840f1bc22e645978a8304b618d432d861100ee328c33888311e9e36848e192b51bb6039432584a70f4a153a080c00f04da10d4213806d004a03dc45c877b0b76103c6f08a831b72096c31a867114e620c48e192b5197a3f7c2a88731025903de213806d11721dec2dd8e371b862cdc54f8e2d0c6a196c2198671106232cc8e192b5197a154407b8ba503460d0a07bc433196618d41f28df3038206ac7128a2b020203da036c3c9061e0f940368473081e37845978de710b60c44651406d974a370c59b8e2d02ea01dc036430f88b2103c6f08b2f1bce36e46f5865b061d116671b8df31c662cdc716857910b6196c7d58cb287f71dec51885bb0d9e21841db86ff292620fc2a2940322d2004c2f58720876f49543bd861513fa02b407d400f801e0eda19fd0ff21da2fdc14a868f1ffd0ace2138c3a801f115c13685a507ca10d42138459086630ec007877b0b761b3c1598c7528de30ac5ec885d03f647bc4b283fa801f30ec0078a7321fe0d7433a833f0da113fe27f8c74801f30ec0078bd718522494637400f801e30ea136c3290e2e109c3b8826d07c21e12136c7710e2e09b421383c90f260f9c5b28e3503ee11647088bc3034a1e8c74b87cf0462333c8fd8fb912420d8c496866910d6338473347cfa8ce3d241b189111cf11e8e1f38bc300ee06940fb831b08ae0f9c5e183c928ce3fd41b18d9d12224b4473c43d987b24a9a3c9c7710e2e109c3c2c8451c691dc638b84270ee2104c1f0883a8ee31c5c20984270e2e10d42198253900a38da012c025002e093c129850f01b61df4171471787560f842138433187610d463a879318551b4656f831b1c1d1aae2088c72875731cc21383aa8ceb2b7418d8c1887b30f6450f426d8cea09b421387168ceb31ac136c427009609b463983e1084e1aaa136c427009619d41f386d1086a1dc463b8c2d15de2de4953826d24611dc6213804b0cea10d41f38785185619643b8884714de2dda3c2c04b15d91dc65bd861127ce48c2368cb6d15c230f46108611246224d470a46ab8d56012c64d46ab809630ea33ac04b147118a664d8c728817102c717840f1bc5102e20d944881fb1b4455e40218206008407e406d8cb601b202ac055081512b635586290cea12b2390c04f28420bb22a2d0830a891aae314900d0516406a314d0270cea44ea137c51904dd14ce5688fb915e5100e6668b81195a3e2c581439d9a9a322c6768bf1285a2e221bcc60f28be15b472b43459a9a18d45f843398ac215e4573431f99da379c3948dd28617109c025420d8c22068c1a29440835b2e4c30887a2809703cc44f830b035a4a94216831f07ce0834079804b1cf23a6c70888b311a229ec9268d8f16c90c7e079831e841b21bc079820d199d0c2e0d680f31089083610681ad01e6012c32d8e791d2e38442b6830a841b21bc0798ccf01e606b495288ce835b38d4079c413086a21bc216880a81a7059c93288e303d9012e0698e350836034c0258dc281a7104c422804b809638d4069804b254a10d474d40d3913e012e0d680d3041a21bc31a8193082616e43ef8721139a15d44c88d81066a1df419c8635032616e4390860f0cde18642e6847507ce239c87d882f0f9e196c0258075007613046c1872701e638a20d6c1ad063d0ce621a880a841b083471a886f01a6083431a83390326511c667837908623a5c73387e51c210de64378ccf254a3a6a19cc20d063f21bc3b8420d81a618d433781ad0c32064c2e68475082618d4a238e331c461f7c2bc860f139a26444388d0e835b034c0868413085a2e9435589cd125a0c7a095c5990efa2aac4038cbd090227b207cc617090204aa069c4350c6a14cc106840301a62d9c74d8ac91c6e16640d684111bd5034e31a8533041a100c4378379166e38d454d8599067208cc40583e50366034c48580f902a10de631a8533041a100c43792a5199e295c5808599035a104465141ad8466068430c87cf07ce064c3148379035a1e14482420d902614cc4378635073a2cdc5d28cb3067218440d1930901ca0834711848115563602106cfc31c52166432d8d8101aa2aac0a7847504190e7643792a5073914ce409886f0f2e196c4448533254a38d422e83ba8a6718d44378cb314ae2c0437e8cbb0c1e14ca444c8cd254a4a4c5d24883914a333a43ccf851105187e34889c90c3e3e149928df28c3f21e4659457b8af6300c30f4883a64a36d230fc1b30c3d21ee6f592a51b851e8e6b987a31b6118d6213843510f638dc43d863511120d8a43dc3630c12196c34889c9249a18d446892a5086a220a31ac86f196610d443d461f8c3e18d2471c01d18d9236e18d93ac919f10c474d480b901638da466c86f199e21bc452c4131965227e4378cce913b104c708489b88262f0a44ac23307452226304872f085a37ca443c885254a11ca442c86f198118d63398634855713048d082ab2381220e2168e128a6710b442e886f0cb6332c654884728762864299487b90de33441b1860910de196c21688798b1a) (q (ReplayFast.packedGroup 6 0x148465f417b881e2e620bac3ed0862006c0cd836304722ddc60d817b0262008c45e81cd0b423d3441e8c7318b61f346288821218d04c600d836302f608e4355866d117608249218ecb0a0d03de079800f0b4a212c31440f38016003c00d83630472109c1e480f307ce0f8461d8ba51be605dc0d281751c6603dc71a866d0412490c0984175847207347a681319c4a072471140f7884e0f24199823901ee117471b81a502ee19842d781311c4607241578e251c52165c06a89c2826308e492192d10c7238943b284331c521e5c25d40f7886e3ee465940f38016003c00d83630472109c1e482b301e60fb40cd88410cda008c50380b3248610bc26a80f7213e49047dc8ba481ef2e8c5ca40f3884e1694420400f801e10d407984271d2a38b45d783e11c1610cc4928cc8801f10d407984270866003c68781311915003e0798635001610d400780230866109c1e480f702ea0f8444381879b8632cca168ba482eb0f241f68101025a4fcc0ba8cd101d22dfa0bac8d1124224b40ba8bc10c2223c40e5816d00fa061c73241758cb64a945e28c9511e23c5c73441019c6e32cc5d2809f1be503de219842707ce0f94006810101ed04b670992a519510406660840f10f503de71b8cb31c46147c6f940f397e231ac0798445086a03cc1f283e118ea0f242138c3b16ee03dc60d8bd903f64e8c0d18f8711ba065432b81cb02da0d8c62d94470d8503ce6358c2b086a03cc1f3843316ee31d404f8bd881e731ac6158433086a0acc21383c900db51bc5ec8c750356211c9ea87b48023104c65887fb1c61003e213800f00963a4c213800f00961c4a007c43307560acc6398c6b07ce2ddc4b68bd88017003c005825b0259003e008800f00160f2408085a501e601b40ba861508ca3ba41a084fb22520e3c230826f1712069464581f7013a247c1ac8b17041a34c20bac175002203cc0fb800f020222ec2d2800b07920d8c10a84331f72069429990071222207c4128c80842b16942198b8d10ba18845be417580da003c08088bb0cda1694008800b0792217c1668457200608546478869165a02cc9eb881f106620b41b185a7200e28b2036c00f02021694036410181e60044005829681e7109c0058d0e80db0e841f6400f8016003c0088101084e342c67c83e10705003e213800b01e6003c008810100da22e43bd85bb103e06941d081bf07920fb480c883506c5040600884270202012a007c00b084e003c0088101170e342c1f38382820303cc005863511721dec2dd8835084e0402007c00b084e003a079c175001603cc5f8824904b70f8467d4249884e0f242e881bf10b60e72079c175037e03cc005842707920e8412483ed04b635340d2885b0c6a196c30893f70cf21a440b689c9030e493468188d118fd09b642f8b2c84b72c4c42d929315e509260ba800b084e2b645f08bed17de18448f4832313922f1c3918437254e2fd20bac00b025a0f9c5c4412d884e002c5f881019a1e103c67640f38016109c008804b00db0f7c685401180162fc2007c00f07ce2e2c5b480f3170d003e007804b0815003e5f08bf308222f72005c26d001e0f8403688bb00160cd43bd8a3124aa00941db86ff1ff250342a288611b3a0e4400880191fbe253c256400b820209b403688bb0cda003c1f0842707920924005817500ee04b46f98e0f04b632a4118912901664f5c26a8d9d091a37fa12dc25b013904b6080800b04da003c036824902ea01dc1e48343025a10cc665412d879209b4007806d02020924005817500ee0d0c45d866d06360c3c1bb873d1b3a4904096437788ae4f5a1a1d1fb04b73ee44908363125a4aec774420da07e24440e04175917619b41f38bc1063608345bf8231225202cc9eb84d51b3a2ec436d8174841b109c1f38ba507c224945cf400b849209b4007806d02020f841f3842707922b545b1800b08662c02005cb3710ba2ccc45d866d001608343ca861316b634d45a7424984da003c0368435117619b41f084270792092412d80771d32384c71b831b06863344118912901664f5c26a8d9d091a39a21a1c1a511a20ddc4908e87125a34d44358e68861f08c49eb8d9d1ffd096e007843507ce2f12124c43516cd08369108a4d038305b47748362820309b403688bb001e040419a877b1462495401283b70dfe3fe4a0688611b3a15141c8801904923f7c38c84ac820309b403688bb0cda003c1f3842715da2ddc03b8c3b18e20c6c0808bd9046244a405993d709aa367462881758e5204b622a902482030c6c03b88bb0cda0f24605837706c631842328ee9068234d42be900f142901b600783e104da0f2403681011172503440f883506c618d409690071c1504b641a863507ce2efa080c06d001e0f841f3826d084e0f2421a8101025a11640ba81c11c1601dc1ec92a70c0e346c50f8671106a24b495d88de83830f84213885b0cb6184430f417596c2216c9528b00825b0f9c5d28bbf10b64a945bf4101884e003c036843507c20f9c1e48bc516ce01dc74a885b0cb60834201406d801e0f841f3826d084e01b445c83350ef63fe4a068391106a20b49fe83631a362834401855116ee2bb46158f7d125a27345888c6a80db0f841f3843500da31d45bb8aed01ee0f6461540f78c2231aa036cc3715c230e45b68c210c2248c449a8f6c801f0ca421a826d084e) (ReplayFast.packedGroup 6 0x5bc21680a100360d8c32f85af18ea21545ec867f18e230ac4ec8847035628742138c3b03f605d43ea8c5109ca14ec3058c610f1a3ed20b7c0a1117e150413c413181420ccc005813108d208e4137843518360c2c2058ca11bc610940b74297a526328a137c0a10666002c0988469047208cc137827908361dca13ccc6b18ea31cc5ec8b770cb2027c9d182a484df0284199800b026211a411c842b04dd04c613c88b5026237ac6f48ca3183607d42098dc3084a245c981413184f222d4098841b081e109c71a41318142006c1b1800b18ea31cc638885510420a5c0cd8b770ea604c41e782a59876109461542978142006c1b1865f001a52bc6288c5b0ec626c432e4279947e09e4263804b183509e651f826f898e012c470425384a6174c5a5854916bd09268a789df06b908f685c837106e60d9c8544229a0520da480242158dfe18544fe420d8ce232320e0cbaf1c5905468b487388247191c32093f1256903de95a944e814310b405040e988e638da060c619253a4edc4de920281674edca2282ea8143028405984331951028605980a101d2030421a842701ee08c45ec8cb316fe2c0466893f3081e07dc9538ca3143a287c1ac892d02460f54645412397b222ec106886b197e484c65d40f78142109c21a80b3018203dc2198cb31602332466892a7024618445118ca30c3e232432b865523d232fc6638ab1199503de2198b7e81e72bb44378b608167028407480c101e603dc2138435065202cc33688bb173e2ccc7098df318563e1442e809d11ae263447d89270bae178451288990f1e0544707877b24aa198c4018dff0e4e15444f041518f1e09747028d350bfa37fc70180790aee030c98a81288167084c05940f781e6084c05080c1086a109c059866d1176054410a81c1124a4c9461d899503ea188442994272386223471280f71c6507060d582131c6e31d40fd88d1081e247c6f58359045239ec061897722860702114cc7511761e0c90985bb049220d423c421596ce249459b4151978a24945d240f78ec2030c2b8882881e7084c05080e90d1208f2050c0e90182169411480a11992028406085a51c16030421a80a10b4a109c1378e94814303a411480a119520284060821501ee18d453986710cb60ca4213843501d208a42d281510ef600948e185bb10a620c401d88030aa21a4c4e487230d623342050c215084e030407b863513e229cc1ae865b00160ca421a81f501e609e44e4924d23de4e442ec80a1077621e44298111284e05b495289f31bdd09e62ea8a730cb62b04349855104f21dec01285bb100620c401d427985fe09e4a2f8fbf1d0503de074822901ee2f6213cc2ff1fa639da10ac45f01d10546665865b160215e46688ac308b104b6311862081d310cc074812d0182054466440e981d204b400580c110a210d421684270866332c2bc8cd117b232a4659865b158503a609680c1001603a41948469086622ec57f40e9842a04b4060842d084e10cc56b8afb15f218d420780e915ee27c45674215842a04b413c4215818222bc10a427988662c0a096c42d025909be4928e2c825b0304096815191760852096c435001603044288427025a383c74c89251c6504b6060800b084e03cc21a821310a209bc22c8151025a382a0a8c1f523de249492681511d2909be27f8c3a81e710d421380f284a7179c129425b837e01dc7d842538c6239842b58e72849306946688e371cd2234490489c4842b002c76b40b39c5a02cc66440999c6a02647084209959622841bf41118222294c86141cd92d214a416f8ec68393062c0b54195873e05941cc41838b220eb20bdc41304a505568b091d1054a41220a8c9c905fd04d62bb88da818310b40608427026a10cc44141358182042e2198bd88183109c07b80c1113a37ca060c1f5086a47bc4938a25018220dc71a40f7884e30ec21a84fe81e72d9c59b8925166502ce2548e948133333c4928e9a801f30ac5bb812318e9002e005800f00360d8c11c842701322fc468782970b4a19b445d802304122e249218ecb1aa634c469582791a790266005800f00360d8c11c83c901e603dc1f0813502a205dc04c81cd1e9a3ee421993e31976072465f409982a218340bb83e10b5e08e41e480990cda22ec10480b3086a490c76585511f72042c0aa8e0f1bfe09e47024155834a07242198cba8217380c73d8e771cae39bc0d288470e52264a04cc15107ce08e4199817b013205dc0aa84131d2e399c03e810a82f707dc1f08239056e490c96888b50c721d940aa84131c223a6c0bd8e8482ab104c73c415187ce0544011889a82a30f9c11c8bc108262f0c33688bb041210d49218ecb176a2f145d88bb910ba1e540c140998b2e03540a8815500ca17bc04c8267058e0c04548417b90ba105209ac0f707c20f9c079800b001e006c1b1823906662ddc61581a5026a19b445d8209086a490c7658c5b18ea314463088470b3904d65bb8c2b034a006c1b1823902f607347a68c5b18a210d463a88470b3a04d4630417b98e6215c00d83630c1a16bc11c8c71086a31d43b3849b02ea1cf46288729055e31842c592ef261e316c98b8b1a82eb006c1b1823924864b4431c8c5b0eca10cc63084f117b103de079800b001e006c1b1823906660f2407b83ed02ea212c3368023041202cc921842f0aa205ec7dc92411976))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c4f8867100120bac17180af005a11ac0c58ef701aa025c176801389f2004c5f1840917c10056005844500262fa456c8bc717de2fd41e28be0802700c4671840f1a0100264f886710181000e4f8867101821e0c3bd800b001a06cc30c86710b62004c16b80032406005c686400380261e0c3bd884f0d9a1b2c00681b30c3206fc33885b1110221fc00180b11a92181477b84ab0316203c8f1400385ae1c1c1d08f591f323e0c00a8fd10e92006438c8f6f051649e4448893712763c14495927311d202a412382b91d863eec00180091a1a12bc04140198bf2213c97240159f323d64383872b0e3e3f2412c8f6f0dc649e40978271126e3b0c15a892b015200e412f8f051f8210243e880ec80270b841838671001a1e0c170801910fe004c34088810ef6002c30c85b1036602040df85b9002a16a42d1810d012212bc7ac8ee51f323b0c1508085156a23947dd892b099606a47e440198f061dec00581b30c3219c42d885cf2406015400bcd490c82029c44540158c3216c40d98081001a27c4338888110fe202400985f91f323f447e08f591dca1f242c3811f002a3c74107837b1831005630c85c925921a62009c6190b6206cc04080bb109e1b343658d490c0a194477b84ab017240e2006c1b30c3227c433885b10322068402c9445276e173c068800d0112004c0408015280602cc44088090b0e006a00ac013036616c430c80a1109e181438e80810112005c00c8671288a4edc0c8848f0b9e20ac06880150342016450580f7065a2d2400382ef05d222048c9915b22fa4774051907281ef0cac068401ba2b6006c1bd90c88027186400b80190ce251149db8191091e173c415801301a1022606881910b9e20ac24786710366236402c81a10032005c30c810101ee47e404480b2820316c430c81b30ce251149db80d111b201640d080810202168c11a85a6801b16c430c81b3002e00643389445276e064424785cf10560284068801500b236b450588d90342003417681a70296022407b80810b4e1dec17782e88113052c34f85ac802b0564009c6d923f21062006c619036606843389445276e034402c88d9001a08ac113810a801b03443388619276e5114080800d0aa216c430c81b30026005c00c81a10ce251149db8191091e173c41580d10112028402c801504a62d244fd882710fa220436c865105d20b14103411195b622dc120400d8b6218640d98013002e00640d08671288a4edc0c8848f0b9e20ac0688089014200341f288d900b2005411a81111df219c42d88587118e020407b41118ce216c442f8651087a081a044c0890db247e43ae82e88217094c080c32d2805034633881b3001a032e1f2820a814319c40d9800d07ca236434086870322173c338861900b20684120820b0d061a04065877b11020282065c6410d0a1a04338888d030a02ca050c5a30b0e3f02044c6c7010213d2025c3d717e1008e21984250862002c6c087ef1b61003630c800c80371cf418f808923b500465018bf0801f108c1e3400d8322351a005c00d0142003c011800b1d26006c006800b0e2610e40058427001a006c21a84330021006e0058c6b001b10cc00680a1001e008c213804b18e50036216800d0142003c01184270096006a006c0a1001e008c213804b0cb2003421a80d1101630ac62887b5108e183c511943b1192156c0658fc318c1034621380a1001e10d4011804b18e9032e628884918b501b60d7937a8017003c050800b047228d200dcb7717b225b461d400f885a109c068801b0196003c0368e0b177e38b421a8e95254e288c1b7940f08663322036c4270202006c065800f01420ccc0058233112a27c40c7800d115e0d8c7488e0b1d2a38b473192a70c16287c4c8806d092639d439e834508ee15a439482aa8203034400d80cb001e109c0e040d18036032c0078c6a81970284005823911760e8a007c42d084e003c00d80cb0c6a21bc32d80d113e203a4085861f02024e8c3088b7e821718d407489f110de33449498bc481d322bc13640d190de03a40688dc3254a328a074c86f0142002c44a8297173103464578dea8197042c13580cb01a2224c213821309fe0402068c427003602844f88363187600346158c710caa21742598c508197003c60d406d81aa19cc3c18f9313e2035433987830a1e0bac17389690582170429881bd07160e5432687da801f0d94007886f084e01b44428cb280db003c21380cb00da21bc1b292a5030e2e941ed8d0e819702840058427046609ca036c365001e18d4036801b0196109c43780e9001629cc33883650d0a10c442f82cd14aa21a4124878102223c6464e80e301ee17dc64887b30ead032e213801b001e0d9445780e880db006c00786350ce20d940508333001608cc44a88af001a05bc03680d100aa480c44080ca81a31864050800b1b363bda036c61901a23bdc0c5806c82df0284199867101aa1e0c065c0c105d501b60b6886f017e032c0368f3906f246da036ca5b14ba18aa007c06d00360284135800f085e2ddc6388bd9084e30ec9d18f890cae288c62d89e91d723182007c26b112601b4615800f16ee027c61d843f17b101b6219842d084e006c050800b112a22bc1b28c2b18762fc41e6806c826319bc901401b8866006a04cc729114e27a200dc4350036109c216817b0131006e21a813118e6) (ReplayFast.packedGroup 6 0x5ec01142858546008a095c12b004505e60bc802284fb1d7c01142798b7e008a13ac70b004509c6356802284df125c011426d855a008a0a9c153004509ae900802282df05bc011416b82d6008a07dc0fb0045022e045802284d31db4011426784ea008a010c0210045052e0a5802284cb09a4011425f8a6e008a12cc2cb004500ae015802284a73ae401142498696008a0bfc17f0045091e593802284732aac01142339e7e008a107d1bb0045083653a8022841728c4011420585b6008a0fcc267004507b6169802283930b7401140d781ae008a0e3c2c30045033e067802283870cdc01141c1865a008a0dec77d004506ee1758022835b1e0401141a985c2008a0d0c7f30045063e3c18022831b403c41884668073068c42a860d07a64c9419d80b7007224340c640d581aa008a0c6c2950395002e35c8023001639220c3c66d111d048e94d827c810b02140914185810a0832036c08500d90416042810482f7021466f4179810a0c220bac0850f3105c604281ba81b3021406c4153810a054a0b7c08507d505ae042838882ab02140e1414b810a17da0a4c0851a75051604292d4828302140c6413d810a469a09dc0851ee904e6042895c825f02143cd411f810a4cca085c0850409040604292b481ef02146b540ed810a23b2074c085102d0386042923481bf021436c402d810a00b2069c36d130201cc60a40d182aa034415382a9206d034693a9150819b31c43948c5081970f346fc40c1857e008a05ac0b51a4102ee1eb83cb17bd02e63bd80228167193c01140b1810202be5538031148502a61718022814f3eb401140a38c7650e2050c16714f2206c44740919b9a02360188c1a811330ac61d92a718e902160428081155102160188a468103002c01140638656008a02cc2e70045015e174802280ab13ac3a785288073215430685af07a60cec38081c7122e1b94031871102e205e40fc88d50271008e60480231ad200c46c3840f2789008e60480311b0e008c01c8da710de18d432d8c9900aa27c407481ac80ab00c41858d868073008c60480311b0e0f0c6c080390852326201ccc09006235cc06f8a17007236c2011cc090046037c02a93c8804730240188d870046369a02acc09006210946c340398856361a00dc4c509a2181200cc67110621bd42458704802b387c0188c3a801f2fc40188d1918fa199c584400d9a4200c45f8400394c200c45194001887210b4007800d0006128c36486cb0d8e1b347ba8001109e1af400c80150fd64b9200cc84f0fc24b9200ac03b0ff9003e36480010006128c00686cb0d8e1b347ba884f0fd24b92006c5b10c3206cc0018d490c8219c4053888b001a16c430c81b30006352405384af00021b244f886710b72003c53c85c91f7603047ac8fa500861bbc23e82f112620992007c5b10c3206cc6a486850d021a1ca238f1d01820b547ac82dd06f63b941078c1300ae2f2c60f8c17181e15b4386400d8b6218640d980031a92029c32086711119000e30c81b30d9227c4001800d087229e42e783b501a50036007820b00320ef400789f10ce2030400180010c3216c40d98081109e1b3436586bd001a0cb417d844505de1cf439285f90956025c00a80550b56169c00d803880ab016402a878315b6344202cc02d012e27c433880c10c3216c417480b119be125477b8b492406076c0d3887d0daa18da00ac73d088e10e422283bd13e219c4060800d036618640c5816b0fda3bdc12080150f06193c1fb869f034e0164041c7c50f8245748bf828f2089016602b80311b96103c23d40579e12311a00cc84f03660062007c0030002213c364800d036618644f883e508b6015c2c2800f0ded015e22d83610ded00e666f82e88037186402a87830b4e2022001c001065e19c40008619001a00e477b94af00060cc400d400393e21864000803900ae00343388ef70b9a213c0d985b100064e04369878300b218149228fc880b300343388619007206cc42780011dee27c402b80030f060304041814500b2407a041d36100b30ed427e8d76800722344b880030d19015e0a0813d24e100e64f886710366000442786c90c3216c401c805700b22234320886502b20cac041405980ae00e44f8884f0d9201643c182850872020e0d98a79078e076c58f405980ae000419582d480af0cc4000403980020cc4000832b0071015633888810f061254901403990e6037c00dc447118d005e06684ed1aa1002663e8031178d000e0a4814b09ad00060d986190b62000440e8003050a00249f88bfa80130a141d240038196000642786cd0d961b2435e81b30c3227c433885b10006000490885cf2406223c0c58a790c8225c46a48159095628541e38cdf152e0baa000c00300161b2400689f10ce20024320888d002e015c1da82eb0d9e002c053864303660a140e486cd015e1b2c01685f9109e1b2435e83050076278c392808d0fee17e436686cb005a278c07081e309ee3cbc7908f351e6e3c8c0008f26802f213c0d9801700330a141e34017850a005c004800b000619c4320888d014e1b3436586c90d8e06cc30c89f100323dd436b83fd02ce034c0f6813b203d006642780090016000c3388641111a029c2fc89c0802f002400580030ce2190444680a713e20304a014009801a16c430c81b31a92213c30284ab02b24fc4001800b0d9a)) (q (ReplayFast.packedGroup 6 0x9610a8081004a00c401d803316f210341338b6c806700cc01dc081004a00c400d94af15d900ce04080250062006c5664025803606dc10a8025175652bc3bb8ae3168a2d0c50b8b31082610e43bc4025803606dc3358215074e2b4c00b8a08803701c457a8595003608540db807101160e9c968810d087e026c012401b8382006a012c025006605fc003811b0fa6104c2af8e18806700c42068c31186a01fc5b640258f5e08342af800702fe01e4127401b80e2006c1118215036e022c1d38595088a04341f781bb0226026c08c401b8c3601c410a81b701160e9c08685950d0206f401f81c1004a006c12388d3030613ac417813a803708540db807101160e9c01f81bd03820a1413a810d004a051490982230cd61654340801b0e621ccc3f18033043a10fc22283ef022608e401d85ff098613240ab84a50146015412c8313027607b41a98041103e05b40e68bf1062e312201dc3a72426111411c83ef0c36043433586810076181428a82d10df6136c1cd948925c500ee340821d088a08e4074403389a6043a00dc1bd0382198c02481bd0382198c3d38215036e01c404583a7007e0a1413a810d004a051430d82230cd61654340844507de08e415f8483007607f4549801b053210fc01941fd8bfe1bec40c8231073607f476741838b62060c24082be84b342048108117233508e61f781131a9508c626c851501d105fe0bf80790fa63102111c22100e1073611186610b96126441141c38fba31220ddc10d058600c43de411b9886157c620408b84623d22038c11b021a0a8c4b18081037a01c411c80a9011606ea078c1c31c71022e33584e904ca035c2ca81cd0b6206f490787030c3a1a0407887ab0c0236b404542398b2a043433582b880e313a4335859526161eac2fe87f5241e14bc0288070837722f43d5823b0ea9046e0dd81b7042a08e401880810236104c21c8014847302045ec81d701de06ec0db8c4904723bc4926892712e628947c789d917e908e661581bb046f10e4114c40d0029075e6308031010239020ddc2151d0a06ec0eb82150f61083662980311c75075e335821508de399a0ddc66b042a06ec11b87b0837708542ca8bc30abe12bc086825b1aa906de21a81b70b2a22c4335844b057106de2ca88b113f619ac67a823912d208320a6c14d036e06ec0e9c85500622bb418b80b71856103438441b7836e2e3a0ddc031081a10fc5f041b79162005a0a6c14d006210341338c3a829b0ad40d18031089e08ec5f88aed25a20f7418b87f10385005e00b820c807f075c0de803f037501de1bf8acb03360594a26403f842a075c04083f100ee00fc240819b107a0dfc60d883d033600c41119099036d00fe0eb820d010200fc0a682290b662b3403e8774807f075c106809b00ee08542ca808107e200fc01882c3058a1854130848b0476074c671841b1a4508a60eb820d0f7a05360eb820d013601dc10a859501020fc401f81bd2062053430a8261091608ec0e98bdd17e6105c5f141d39d5e1a0406b8275016205146d6902f200a070431f414d833620f41458877206901de04083f103ae08342ca821500ee05344fd819b107a0b141bf808c829b01dc06b814d038206f42ca808107e2075c05488010606246c0608012829b06f42ca866b0a5219140eb820d042a1a043fc80a9029a065c0cd81610c2a180c6d6414d81020fc413182c50182074a03bc1bd0b2a19ac294864501020fc401f81d7041a0854340861b24260afc3fc87330152096413188d319ee49fc97180c1029a004c0e982bd02fe01dc114425981020fc40cd883d06fe03040a641d78cd6165410a8681253a06f413a82590a5a14a490782d903ae321c322880108ce0b1c30d82be858f02041f8803f01360b1401881d3087e08ec285830d0dd50b1601f883d013642641619034837707040dd42c3891214f2160c43907dd0afe26e84d925c617fc0334113880a0bcc08941b787e200fc860837f036e304215ec85915c50ae6350841d0d4d0ade1ee8b76856b00c45ec42b380f22692151c5890f560c1415688bd116e0a8c62480c10fb90a8e3d88209806210340608c3a823732d43c587b082271ad45d5410f821e001c08982a31fc504660038fe502324082087c10f023502d6684820906ae2b2a01fc0b5007d00ce0198bf0855b15342a585ed277502963a480a505790aae0858406817700c405d42a5989221bc72342a39b461be2150c55323ad02d61b2862701690a5e3798dac824315b435d411d83b20912089c11902263f62087c117021d046e08d812102390a2e8028feb070240d2137c26f1c7e159459e426f8af2158459d404b8062012a127c03116f108be0c5802c838700c4628417f90462dba0a7cc0f006236fa095c4210062107a087cda30236043c834411f8dce0b2200bc433002d03fe62a87951899005e00b88c10ce603fc82088c681ff03fc00b88c7031e0a2a07fc01712d22c944634059806221bc70d404f8d8e13ac08f4017802e03fc0e1826f045e08e4040804f12d204ac22588c2809f03fc0e180d5047212040bf81bd00930c1c02c40178b3206f406a868d01fe070c0a780490472093c3438673002e35440a2864509d64a7476c888f02fe25a40a4871b003501260278049029d061639280de80470614011428b9072008a0e6c1cd00450096012802282f7) (q (ReplayFast.packedGroup 6 0x1a144bf885f0342086c28e86510a2a112c1208047103e05840b6808103a6111c04982f500de1cf491581130801024e04086370396042427990db045a4432023c0810482207c34281610b6e00740e984470126011c13981cd0312062c0a680e9011a280c06d8d1c826303a4046886f1b9102160c7805701aa020427b80a9038205840b2801d10e6231c1428275039606d433b8131048a077404280d0850b02a40e088c7048243c4872911f220a09f653f83690f8d09d60e0886f04ea06d617c81b484eb16ec40f8161003a05b433b8131048a0774279818b010a03445f5426f97f206620f0c57d09d21d5474f82fd1e01017e433805e822b020408a4047808e078404941978cda127a0a6d3f10429016612081e300b203a4009837b029902162dd80c722d22c644b58085111904fe0188dc68263076c12240f78f5a13ba033c0f700cd01be09f806e81570704a09406fa8e202ac037900481570aa44d74065832e04c40ce4045808a02ac0324265a19a433c3df90ca84b715f4274866b253a4b149f5852a84b31b2436081010341093e280823a848f18740f7424392a6013c8f14239905620c406f4237a232443c7fe824321d505fea4783f70f7e05fc86f42318462473c3e091c484631f2c3df91c8830b17cc2da8184827f51c4153813e845f03d48bb82912299089e83b907b0f7e41e2111c61116ed06460c887cb0f8a458a0c8d1570f7e4562096c591009902d67d586250259013630b80b509021cc47ce4049809a05142e3819100924fc414b84df016a031a110c22103ee1d6a110c7b9179d08560e080c68323064411741af835e3bea01ec03d0dce140c28242139156391c6248cb5254a3932106cc6700623912105c08107d1082635d80f10e52003201dc03b1c7907f60fe90bb06f644fa0fec36b06d242b20f6d18922e2451c84286a9238d0426084803104dd074e1c9844707d10006418882b0002037a0e6c01d0b6e058463c41cb9a3a00c45f641bda4264b142be89fb26dd03d63df80f483772d0472085650d7506de01887771d8a2b7a082c4391bf1036e0b6804d1b56036c27b84f3051101f60dd82c315aa1dd4018807d0b65021e0828086832b000441f4183835e0be411240a5a316474c8e69087014a471a076c0ed0f3e03dc454417f85520a4480b40a5853e1d3405241538c724a02065c3d102a502ee05d80cb1a41054e1528240829b4584898829d201904fe14d82b12001049e0938f1306f63d1a093c36b06d23c2a08dcb5d01de34da08ccb0b18fe03bc693406580ca00b208ac0411681043e63a886f1d2900de25c86e1006e23aa084c1090672159462f410986722ba207ac0f522960a448ba40f585360a9c89687bf225d03a60468c108193020404840b58902234c5368487105613ac06f408b8cae3e6a02ac021243e015203fc1950169013e35f804e80db157409340198efe0062024c22700d9010e0218ea88067015401c80210062006c0248589054600cc5ba8b7316e211dc2b583af23ae02fc248808a806701242c4805500720084227801b00661edc15980f0804b162408480248093015401c8031003601fc0248b7718b600c46288031093a184c84582b50f6e16bc38080b6809301fc01c810d089e012411d80c90e6e00c400d8c5b00aa00e40108031003603a42708c5281d3156488b8031155a422c26685092225032601c844f009201fc02a80310036005462d8bd90a8603c2024c03116ee015401c8031089e1ec40788049016f1114615407f8062318202ac055006201fc630408b960e015a02ac08b004250242cd8039003601541158855081a14d401881c1016e03242ac8c32819314d401881c1087202dc2ac8c251ef62f4a05bc10d235a11448e581e3208650fc08a84df059e423a02ac021281200e4086844f047610fc02a808b804250242cd9255007200c400d8c5d18d201fc631855901160ee45bc860d006208848478445087e30b461e87bb07a6069495380b7143e045495c408b8062318c227879d01de423c17c91ad062e2fca03fc021019101e623b82a08073008401c8041027e0ad2020c03115d900e60108031089e29045228aed0b42014c4fd8b770f6e010462892550f62103401c801500e310e461540418062006c01080530b4227ec3db8213089e010429f8c60808300c462d8477095e154c1988040809301e430981a507a6072c48680f5041501063e691d6807f4fc42914021916e113c3d8844f045210e401040278c76009a010c03f00821f9c0188bf1148630ac4ec8a2512fa070402485a1046a00840a9404980623e3c57640418082012201fc8b7089e1ec401f80418062105c60d403f80622ddc01f8041009100fe02488550062015401f82b5148630ac1e980b70de2245c19d86e5062a0cf40f9827701ca0824203831310da09f202ac44f045100fe01f8b23009200c40e98bf08093113c45b87b0807f22dc22787b1007e01062278236807f00c463388b7089e1ec40188c2b16ee0f4c0d289d9144a1e1c1d88a1f125a183442a80b703960a545f8403b8062316a019c0310036316a012c7ab0559006e012801b006602045a040338cd63fb401282150f6231242098267002900960db801b042a00cc0188025037e2bbc0a68af0806700c422781b7042a00cc408840d04ce30fa019c025042a113c0df814d0f61) (ReplayFast.packedGroup 6 0x10fc0648111001620fc17d86f30176004a01ac865000e02c40c7805701ae007415580a7000203540408b59001e006621f823a802708c405240118882231a007cc150191002634f8180800f029c000808108720d7c1f4823d012100060c7805701ae001c0048687001e02c40ce84cf22aa00440538201009e04dc00080728023063c05481c1001e063c040800900ae001c0088131001e02c40c78057019e035c003819d099e0024343915501020354054844507d219cc0508acb009220ac0088035023a186400c8095002500d62258183118e0fe2008c0d722aa133c0408673012208ac73685110a0209cc222820a801f0024003818f00ae035c06780a90102003c058814502f600441c9898504b200d40cc814302d612ac91f884f07dd00460bd80cf01ae0514008826f0332029c1cc8259028605ac030862e8023063c0cb808100361aec0bd867304561d64736819320564b440f08075008a01a42a8873f1f4e00dc0188010806f03c400a820d1a423904726860b013100d61158182801f063c007800902da020401b881f106a0a9435784f3041900260c780810012007c01a818f00ae001c058817b01020354004824101ae09bc0d88047033a455430c801910560194342885f0d8a074c7cf806703dd0196040818f00ae035400f8009008e19cc27b8873050a231c10780a0808f063c02b80d7000e09bc40f80b102f6020406a800904820e4c419882d071a389c125804680b724bc0b4812a808f001400f818f00ae001c058817b01020354004824102da033c05484f710e61cf4142885f08821b140bc82f501c63e7c0838185140614740494037831e020401ac5bb263e068200fc18f001f07040544009800e063c02b80d7015202043398681008e029c137861d0012146c489824b1cda0e4c1c681cf03b204dc324803f001e094410a8034801f033c10a84848013063c02b80d7000e011c053826f10ca083c33980090d3e14a431e84eb026e09fc039838d00020672004c18f258a015c06b8007008e029c137801b01520204968800f28d20e4c1c68137001205ec1288735003e00d60378002803f063c02b80d701aa025a004c64903e6029c41992d10c3a020400d818f032e1aec34080d5003e06c45a681ef027a0bec31984391406089c0048bf10232046c018860b168233cc69290b11a31003e0c780570ce6001c01a855125a24b1406b8047014e09bc30e88650102006c34080a9062a035405f85b113e2024400c80b102822d3401b863303be034c0008f9f0f1e280c0074037831e015c06b8007008e029c137861d00361a0496880190b62219433980b102822d3401a85111922042c1f9824700b627c405880810b72063c0df84f710e60fa400082830e8208dc03290d921ba43447f8829d006d0196374876913ce27ac613926913b611fc8774047800e063c02b80d70ce6011c01a851b00ca09bc233819880cb063c02b8673000e011c01a851b25a2035c06a861d00fe074404b81df003e01ac042806503420e6412c8971078218ba042c07f031e015c06b804703be074433986a5000e00d406780e3032e1a04040816710fa14742fa8175089901fe02386730d4a18740c78057000e00d428880cf01c61a0406b807f010a0e4c43e8c91033902160c78057000e011c33980350c3a01fc28d81970102035c05e806480ff07bc0d880b102f5011e0c78057019e038c040801b0d02001c0b680d5017e08ec0e781db03b21874023807f04aa059c0bd85bb03420964317869f0c8e0a0c0518475010a120c6a48100810b1cf4037800917e207d401885f113ea182c68a407f800e063c02b80cf01c60354040823b008e51a430e81d903b6006c0b680d7017e09a41cc882d00fe021439e8bf1012b063c02b80d7019e02a4068806f10fa094417b86df1f3e037a042c61d032e006c34086730b1e484c965887d0a2a19442fa85f313de031c38c8b1902e2113203fc81f003600c42f882210cc2084448c85130b8617143058475259a03c2023c61d03b2076c0e78081031e1a0406780d50ce616c44f8809101620284565817b048608e414393f1012900d61308e6d1d9d001e0c7805701aa02a402380070afa4b140f080811f1a092c01a82fb119500d60b2823b031229a4064400782c600a402380810036063c0cb8165026e0074054805701ae033c06a8085000e19dc222823b0312062c0ed82f502e2210c01a807f01fa02560378012806b053c074808d165604fc64f934d1ba1001e0428163008e063c0cb8165026e007402b80d5010213dc4398677089a08ac1f78113000e4074814900504fa40c2003c18f0152011c04286730102015c06a816302ca04dc00d81970b6e1a04226822b003a19dc01a86bb02c201f430d803f039a48bc17c8006806b020434f858f00fa0252003c3ef0226001c0f6803507ea421c08b8778806b1f04140914d211246348bb80350e89001e00390330f8240c204ac08107de044c81b4085810a063c02b80a9008e16dc34081630a3a146c06a818f0102006c35d92d102c200a433988e30e7a025443e86a500fa3ffa04ac6810b761c1434d810102b20bec0bf800c810b063c02b80d5008e4b44040801d01ae19cc27b887304c239b404a819b06ca01f47f98ffd1fe21f1c53f404782c6059409b85b7031e015c06b80d50152020433984f7010a)))) (q (q (ReplayFast.packedGroup 6 0x30ac99289c923e6083405a841718e619c4107826b0242316a023c43907a1011618c800c8087400c33688ad093e04e40a54041831a27ec30a88c50b7614646ba403f810203c201bc081139200dc35d859f006231ac0578e1523e61a443d8820d0cae013462d4037806231ac014c08128c2316c34a91f30d221584106865301f2318200fc081189221740fa867f04ba3e14720898d11f60074072801f0f1e226450e8a2306de085c2ec85dd0bc600a407892152436139471e80358cca26ea014c7290aee12fa00fc08118923a8490c8e3d02be03c200ec0811f0a23ec10c8135240e249c0788843144a160c96b91bd0c8a33fa00cc081003638f465a8b4124aa0ecc07885431c81004e1e8845280231e540cf8a1d143e489c49681a50b5e18340ff81c525a64d1a006c0810019003e1d4845280170aec7c74009838e054a003c031056d00162078c4880071af436481948003001c000818f0152015c040867309ee21cc0028271111a16ec32386410006006c0f29213037a1aec9b782fb001e18740d78c1d089a0b9414b800d001209940058011003203d400991de80330f8c1da84fd0191003e0c780050006006c02b85bb242600040f2936f01021aec06a84f701520bec4398009001600440078873219a099453f815113ce42cc091828f1e210046439915322ca047c4f38c2704f60be483f400f86f6004c8ec80431252309c13d82f92125002e8b391e10026433a004c009232d000e002818f00ae02a400080070022070400580810ce6223443185bb0166035c06780d509ee21cc17c82fb05ea3e34083800f26be000c04b85ed094e09146c580b1042a052402c82648023063c00280b304e2000402b80d7019e0354054808109ee21cc0e082f905ea002c007844500060a9401882a515da043c63080cb08c5000e11290bd037205149718ef30005003e12090f1214e4394009911e801344cc85a918f232a274c373874300b90016007844b001e007c008802904560064007818f0152015c06a8001000e007c0048011005208ac34e821f000a02040588397073e21f422282fb05ea1dbc7b08f9f003a052497193f100de0032014c0010012063c054805701aa001c00f800f002202fc33981b5005211143b74029862a02041e48445003207a473680750aa200a4020878908a500a65a08df9025223ec3918015254e393200cc081255d004604088c6801f02040c780070012007c02b80cf0152003c008885f114603dc0d082f90ce64d7c53b84a7040e00a40a44011918e15f417c82fb1ec9003e040818f000e007c054831500ae035405f800f0442002c5a08cb500223902007c0a900ae02fc0188bd9001600c418a8081001e2bb40fd8031062a3184008c565011d003e3bc8c350aca03bc38781248013007c0038001031e02a418a805701aa0204004800f05f2060435d82fb1d42032400880310096114c20489730ef21cec5e640118e5a3122007c18f0102003c0cb844d01920204968800d0e7a0bd44ac8a02801f0204463885f0342024460a9405076a453a004c081012202040c780a90002007c0048007001e231c0da8011003208f49328076803306d41ad9404802312d422283e8801f0204456885f089204c40d0914f28090026343801f000e00040c7805701aa02a404082f9043a0024456885f0892228c09881a1229e056c0058127021214740fe4009803e001c0008081118e08ac04883f1118e08ac03b823d088a453a003c18f01520704007818f00ae03540408019000e029c0088387041e00040408009088612d44634009814e001c41a818f00ae035c008834f04aa05ec43a936d0ce621940a08387001e00141b2820f07e602a404088730302002434e85290d760bec32282f5029a04ac4b38c27001a00d401b822f054e064201bd1cf22be0a348c0403581ea2f9c4ed87c12321004600780a7000e20cc41a800106a20014432820f031e015c06a80a9010219cc1cb81370c921934100824f0302002430e81d503c614a417d86bb26de3e7c17a803f01be031c00183f70106069a007c20f031e02a4040800f03820042007c007014e003c1c38137040207cc41a8365041e0fcc000818f00ae035c054808110e6065c968936d05f618f42a880370582020400d86bb01524b4493781e105f6336c1e4836507e60c5402b80d5017e4b0417c82f5044e448c01a4037a222438402d8042806b020400d86bb25a200d40188453036e2fc407f897900f611c201ac01b01022d0465a8593025603bc07580e70be205f40b9896715421d2a009c6b713a5003e0c78001000e0d941f98873001e3c1c78f8f3300b6274a007c18f0152083c339805701aa00040538007000a0d44419839701620d3c0bd800f07fe0d2443280810a3a194406c851500261a8c01a87f9002100d604084ab09b2026c03e81131fed004e0c78007000a19cc000839707fe0d44053883301620364054801305ea0bec0ae4013831e083c05480810ff2004c96880108027063c054926f041d003e1ff80b1036217a40f581e710ea036403482fb24de0572003c8650002063c02b80d70162001c00e82ab06aa004c105800e8027001c43280b1031e015c06b801d05560d5410580350ce600040c78057000e080c43285b701aa02044a986510a2a26e428e80a905f202c406b801d05560d54053881507e6) (ReplayFast.packedGroup 6 0xe04080130002005400188ab000a21bc087885d004e083432a8609002e003c004802b007d00260048012802f02040098027041a1954001800500020054455810f10de2bd400b8c6101e6158c0164027805e009c01f402f8102000c4558005002602bc0968009001d00b656180b68013195c437902d18c215547cb80010011009e0408001002a000c4558005021e2174009886f0c1e009c00786570057159c01140278002004c437801701e63e844e480098e4611140444005810222ac0098001002a02bc0028031004e31d45ec820d27461c3432b800f025a00fc2ad857518c23f0c57640058102084a001c0810172004c0008015015e16ec00180090f421e9c0a48239019208340108005004f00c463a832117b1008604080011b0a0a92004c081015e000c05c81c10026200c3ff85510e4e0024437810f004200fc3078027001e09e42bf80f318c23e8424e800d139a264425f40278102004c3078001002a2174437865700474fb405b402181020a940008015002621bc2cf80f3001a002e00580b6801302040e080b90ffe45a44018551015e000400185bb103e004c00a80270202008c446820d00122c4441680211391009e04080b90ffe16ec3988719001a00fc013800f04f2090487f90ed17ee0cfc14983912215009e040881f002600544848147041a272441a80219b0a020425e8e4c8013020405c80af0ce219cc106800f121200fc004813a80270204359400f810200ea001c0b90f52489409780ab00be213431c916901be071c07640018102000c00784391bf2004c35d8c49088210fc7268cb50002391c40687c9016900060408003001e312421f8cb503ea110472680210d0610e46fc80af004e38f433584e90afa4f0450b86210be6392c429832702aa00040fc825a804f0204001800f189210fc65a81f50882393401084391bf2004c35d83150cca4c944068621132a1e3c3e487c30c5a143406180c11682040c2c5831302ae1532010c0810006003c21c8df900261aec6248e41087e32d422087471c99004e0408003001e312400982a5196a11047268021008a1ec2010c0810882000c0078013054a32d472381050102393462480af016a1cbc40685510c12183c3c7820d007e01540268e3c802713840408003001e10fc65a8c490f62110402740038102004c01884410056016400181c100422d0421f85a1196a46b445b8026804302040098031004237e421d8081021a004c01880590006006c71e8441196a00b472083b3004d0086040801300620164001801b1c7a04340108e41008e00b612b8906804302040018059002600c42208e4d087e0ecc65a8a170f61000e0408013006200845a0805b1c7a030c35d802b088239340018e410f2a0122001c43f0102004c0188441196a000c013c04f0f61000e0408013006200845a08cb503ea030402d8e3d0186110435d80590056009c72680af10ca012c001818709de015c02e837509be1dac016800d2842478c0288d1704c600fc2718e44800702040578013006211047268027005601640108b4100b638f465a804b0cda219406080c30d760fcc3b081ad005e222c2ef881f007e0c9410694670a72008c11d8dcd0006151c6fc402f810206b43b088731c7a02bc440806106ea072444b802f0b061a7c01f934b1aea139c87a402fa35246140439137026600bc376837d01b901860d4800d00c241bc119906720e204cc1be84b080c3160c34f873f007e1ca482f404b81860184102823f00964162030c08110ca07d406080c30062061c277805d087233f46fc80e50a9e151c3268dcd0716101a02ec08100621284253803f029208e46e68fb31c89016e0408059004e11040098031015e19ac060805b1c820d1c2fe84e90be623040008865031e17ec0aa405b8102004c01880211682110435d8e4d087e097465a40218102004c018843f196a110435d8059004e3934060806300421e547208d330206192c32684390626101c6fc827701890166040801300620a9465a8e470056110472680b5020900ae0408027002600c42a8802b1c8e015471e805b1682158c2ba80591c81016e040802b002600c40138e4700aa38f42c08e410ac2099c35d4055810215442aa856f0ace016a015c0810aa2009c009803100aa00ac71e843f00ba1aec92a88b7007e1b742a98b510a7e390202ec0810aa2155c2b8856900b739045a089c7007d00ae02a8027002600c400d802b01021aec2a88b41037615dc02cc4e926fa00fa02ac081002600c422087b1087e32d4027c08100620114726404b8a4a41aa010c081004101263338047887e32d2022ca170209009e040878f0043110400980311c9a10fc65a880d0209004e0138081189210fc5ec843918564c944b98012801f020400780450d75003e018843f17b2003c18a84410036138463a8c5b18e600e402a8021007e15ac2f28c610b124efc4fd8a0f128a319a007c031001e009e2208c74801f02040188c6b1126003c46388c30382012402380c1087230ac0d5895f28620cf4013826c809300c4038809f264a2ddc4e489f123e6319a007c439006231ac615800f013e2dda007c081006231ac1d48a43185606ac05a932512be15444e491f3041a012404689f118e6245c70a81f30c1e00fc00683d1252e003ca1886bb062a0cf41c2825f01820382024c0810062)) (q (ReplayFast.packedGroup 5 0xabc01f4011810219b4a57823513e2003c1df8e6d041a162c2d784bb03ad001e04080090d7600140018001002a001c0188e4d1682002c0088cb5124a09747c28df903ae2434009861d0366007c0064013810200c45a08cb504762eac6a781a3002e271401f40118102000400a800300121aec003800b0062393442e8b4103ee00142228df9254e287450f8359125a004c5d581a5002e40fc4e2800f007e186c2c789b303ae004476d820c802f02040b681771dd20832009c081000200540048007006239342228df9254e288447f8a1f1322287400186bb001621745a081f7000a19b41158e6d13e208340068013001e19ec0eb8d4f02be00fa009d2d10afa00fc0eb860b00d9002e04084b6800f2bb40038c75001a0204624800100160052003c0811892000400a8c7500121aec576831d17b23e144b984530026001c00640138102312400080090d760c7463a801517b236147c289f911f6263412e81d7124a30ac29381fb10ba19f40028873000602bc30e81b313e20034106801d01ca039c00992150af6139428b800e802700fc066857700f6182c3eb84c10fb204a43c8803c8013020400180050002005400d88b724aa003c01f8009021a004c0eb8017189231d42a18bd9205600cc02088351b09005e04080030036003c0028009021a495401f88b70382000400a8031003240ac5d58697041a02e405680fa8027020445b80250765002604080050006495401f801b001e22dc0e081152562168402989fb0f9a14fc10680791d0e00e47204005810200040e180810009000e04080030002070c0408003000b1ec40008228800702040098003000a00c44378cb500124a4c5d54009810200c4000801510de32d432d93a31c9a1aec00489c9249a23442238df88013020401880af05fe022c8f98a3b1682003c10686fd007d001604080030026002400b88c7000a112c5ec400581021aec000801503f60014040808b23e6003c1068f530902318412485d515d9005e040800900061aec0098001002a005c5ec802118ea1c349d183111f0a1a2c57689c9005100860408001002a09c4223800f18564e9404540178896020400480171892000c35d8013000231d40108023088a27c4044820d14461c8c30488c9006e4f4407940238102004c00080150446163405b40218102361462440178102004c32a8657041a003c01088d28013020400186bb0026000400a803f0ae600244638c750e1a2f6400b86550cae0834007818f0b76008641a8020802f020400080150d7600fc2b9870d17b2217430780228013020401f860f0ae6000400a844b17b207ec34a8005939249348f784471855) (q (ReplayFast.packedGroup 3 0x19b400486bb000e002c0188c7500222ddc30e94af046a4a64351800f007e162c0eb800d04120c6412640118102000400a800b006231d442e800700121aec00180050cda00440eb89e914460dbc04e8bd9088a41040098c2a802302040058001002a00c463a885d0cfa001c0028003015e040c38a858b17b207ec04e8409123e249c492808d144a30ac8de834d04a61e3c0078d330a9a139432584a70a2e05bc106400b8102001c00486bb000600143368001002a312472681f7001619f442e80111756005c0eb8715196a4af446b891f124e176c51291bd0f1e1604699800f09ca00d200bc08110ba07c43a88cb48027) (ReplayFast.packedGroup 1 0x2040038c49000a000c0008015015e1f742079003032e22b40a581391b99001e0408031000a000c0008015015e10346c2804318e500160408003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36121 : (runProg 6 (evenMask 217) (s36121,get4 s36121 0) p36121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h64 h78 h84 h87 h95 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2889,Z6779,(R u1 Z3 1)⟩,⟨(R u109 Z660 109),Z3843,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u95 Z1505 95),(R (R Z5095 u22 22) u78 78),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u107 Z2239 107),Z5682,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z164,Z3195,Z7108,Z164⟩,⟨(R Z962 u23 23),(R (R Z4458 u60 60) u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1768,(R Z5200 u84 84),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5844 u60 60) u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z335,Z3397,(R Z7343 u16 16),Z335⟩,⟨(R u87 Z1186 87),(R (R Z4781 u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1961,(R Z5363 u84 84),Z1961,Z1961⟩,⟨(R u113 Z2557 113),Z6160,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z480,Z3632,Z7558,Z480⟩,⟨Z1327,Z4936,Z1327,Z1327⟩,⟨Z2079,(R (R (R Z5461 u22 22) u60 60) u124 124),Z2079,Z2079⟩,⟨Z2778,Z6444,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2965,Z6819,(R u65 Z27 65)⟩,⟨(R u95 Z758 95),Z3884,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u30 (R Z1544 u22 22) 30),(R Z5127 u78 78),(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u45 Z2299 45),Z5716,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),(R u95 Z3244 95),(R Z7184 u16 16),(R u1 Z195 1)⟩,⟨Z1001,Z4563,Z1001,Z1001⟩,⟨(R u107 Z1815 107),Z5242,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2482,Z5964,Z2482,Z2482⟩⟩,⟨⟨Z372,Z3463,(R (R Z7396 u16 16) u64 64),Z372⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4805 u22 22),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1986,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1986,Z1986⟩,⟨(R u113 Z2616 113),(R Z6236 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3683,Z7668,Z512⟩,⟨Z1360,Z5002,Z1360,Z1360⟩,⟨Z2095,(R Z5493 u22 22),Z2095,Z2095⟩,⟨(R u87 Z2817 87),Z6524,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2998 u124 124),Z6872,(R u1 Z44 1)⟩,⟨(R Z827 u78 78),(R (R (R Z4177 u60 60) u78 78) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u95 (R u87 Z1613 87) 95),(R Z5148 u78 78),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u109 Z2320 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z258,(R Z3312 u124 124),Z7255,Z258⟩,⟨(R u87 Z1071 87),Z4715,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1863,Z5293,Z1863,Z1863⟩,⟨(R u113 Z2508 113),Z6024,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z393,Z3519,Z7441,Z393⟩,⟨Z1275,(R (R Z4865 u60 60) u124 124),Z1275,Z1275⟩,⟨Z2020,(R Z5402 u84 84),Z2020,Z2020⟩,⟨Z2681,Z6296,Z2681,Z2681⟩⟩,⟨⟨Z579,Z3735,Z7749,Z579⟩,⟨(R u95 Z1399 95),(R (R Z5051 u60 60) u124 124),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨Z2177,Z5603,Z2177,Z2177⟩,⟨Z2843,(R Z6672 u64 64),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3137 109),(R Z6928 u16 16),(R u1 Z100 1)⟩,⟨(R Z906 u22 22),(R Z4274 u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1668,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1668,Z1668⟩,⟨(R u45 Z2336 45),Z5807,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3341,(R Z7304 u16 16),(R Z298 u78 78)⟩,⟨(R Z1142 u94 94),(R Z4757 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1888,(R Z5341 u84 84),Z1888,Z1888⟩,⟨(R u49 Z2525 49),Z6096,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3579,(R Z7482 u64 64),(R u65 Z434 65)⟩,⟨Z1305,(R (R Z4895 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2057,(R Z5435 u22 22),Z2057,Z2057⟩,⟨Z2734,Z6364,Z2734,Z2734⟩⟩,⟨⟨Z606,Z3794,(R Z7850 u64 64),Z606⟩,⟨Z1440,(R (R Z5077 u78 78) u84 84),Z1440,Z1440⟩,⟨(R u43 Z2222 43),(R (R Z5644 u60 60) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2870,(R Z6732 u16 16),Z2870,Z2870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2893,Z6788,(R u1 Z8 1)⟩,⟨Z676,Z3849,Z676,Z676⟩,⟨(R u30 Z1520 30),(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2243 43),Z5696,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z172,(R Z3206 u94 94),Z7134,Z172⟩,⟨(R Z986 u84 84),(R (R Z4502 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1772,(R Z5204 u84 84),Z1772,Z1772⟩,⟨Z2435,(R (R Z5854 u60 60) u124 124),Z2435,Z2435⟩⟩,⟨⟨(R u87 Z346 87),Z3417,(R Z7360 u16 16),(R u87 Z346 87)⟩,⟨(R u87 Z1190 87),(R Z4789 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1965,(R Z5367 u84 84),Z1965,Z1965⟩,⟨(R u49 Z2576 49),(R Z6172 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z488,Z3639,Z7591,Z488⟩,⟨Z1341,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1341,Z1341⟩,⟨Z2083,(R Z5473 u22 22),Z2083,Z2083⟩,⟨Z2783,Z6456,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2972 u60 60),Z6829,(R u65 Z31 65)⟩,⟨Z809,(R Z3987 u84 84),Z809,Z809⟩,⟨(R u95 Z1601 95),(R Z5133 u78 78),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u45 Z2307 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3258,Z7191,(R u1 Z213 1)⟩,⟨Z1005,(R (R Z4580 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R (R Z5255 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2486,Z5980,Z2486,Z2486⟩⟩,⟨⟨(R Z379 u16 16),Z3488,Z7405,(R Z379 u16 16)⟩,⟨(R u87 Z1229 87),(R Z4812 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1990,(R Z5385 u84 84),Z1990,Z1990⟩,⟨Z2647,(R Z6252 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u43 Z530 43),Z3707,Z7675,(R u43 Z530 43)⟩,⟨Z1368,Z5015,Z1368,Z1368⟩,⟨Z2099,(R (R (R Z5503 u22 22) u60 60) u124 124),Z2099,Z2099⟩,⟨(R u87 Z2822 87),Z6546,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u107 Z3037 107),(R Z6877 u64 64),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4189 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1617 95),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 Z2324 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z272 u22 22),Z3317,(R Z7282 u64 64),(R Z272 u22 22)⟩,⟨(R u87 Z1083 87),(R (R Z4726 u60 60) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1873,(R (R Z5304 u60 60) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2512 113),(R Z6040 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z398,Z3525,Z7448,Z398⟩,⟨Z1281,Z4869,Z1281,Z1281⟩,⟨Z2044,(R Z5407 u84 84),Z2044,Z2044⟩,⟨(R u49 Z2694 49),Z6308,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z589,Z3758,Z7756,Z589⟩,⟨Z1413,(R (R Z5058 u22 22) u78 78),Z1413,Z1413⟩,⟨Z2201,Z5612,Z2201,Z2201⟩,⟨Z2850,(R Z6688 u64 64),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z3145 109),Z6976,(R u65 Z117 65)⟩,⟨Z927,(R (R (R Z4302 u60 60) u84 84) u124 124),Z927,Z927⟩,⟨(R Z1677 u94 94),(R Z5181 u78 78),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z304,Z3357,(R Z7315 u16 16),Z304⟩,⟨(R Z1146 u94 94),(R Z4763 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1918 109),(R Z5347 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2529 49),(R Z6108 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3599,(R Z7488 u64 64),(R u65 Z449 65)⟩,⟨(R u30 Z1312 30),(R (R Z4905 u78 78) u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2061,(R (R (R Z5440 u22 22) u60 60) u124 124),Z2061,Z2061⟩,⟨(R Z2759 u22 22),Z6388,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z613,Z3811,Z613,Z613⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5081 u78 78) u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2226 107),(R (R Z5650 u60 60) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2875,Z6745,Z2875,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2921 113),Z6796,(R u65 Z19 65)⟩,⟨(R Z693 u16 16),Z3868,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1526 30),(R Z5117 u78 78),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u43 Z2249 43),(R (R Z5705 u60 60) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z185,(R Z3210 u94 94),Z7164,Z185⟩,⟨Z993,Z4528,Z993,Z993⟩,⟨Z1778,(R Z5209 u22 22),Z1778,Z1778⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5863 u60 60) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z356,Z3434,(R Z7380 u16 16),Z356⟩,⟨(R u95 (R u87 Z1194 87) 95),(R Z4793 u84 84),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z1973,(R Z5371 u84 84),Z1973,Z1973⟩,⟨(R u49 Z2591 49),Z6188,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,Z3654,Z7618,Z500⟩,⟨Z1348,(R Z4955 u22 22),Z1348,Z1348⟩,⟨Z2087,(R Z5481 u22 22),Z2087,Z2087⟩,⟨Z2789,Z6476,Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2989,Z6844,(R u1 Z36 1)⟩,⟨Z813,(R (R Z4112 u60 60) u124 124),Z813,Z813⟩,⟨(R u95 Z1605 95),(R Z5139 u78 78),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 Z2311 45),Z5746,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3298,(R Z7201 u64 64),(R u65 Z227 65)⟩,⟨Z1009,(R (R Z4612 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1840,Z5263,Z1840,Z1840⟩,⟨(R u49 Z2493 49),Z5992,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z383,Z3495,(R Z7410 u64 64),Z383⟩,⟨(R u87 Z1237 87),Z4839,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z1994,(R (R (R Z5394 u60 60) u84 84) u124 124),Z1994,Z1994⟩,⟨Z2660,(R Z6276 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u107 Z547 107),Z3713,(R Z7684 u64 64),(R u107 Z547 107)⟩,⟨(R Z1385 u31 31),(R (R Z5026 u60 60) u124 124),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5507 u22 22) u60 60) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2829 87),Z6560,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3047 u124 124),Z6898,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4202,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1636 30),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2328 109),Z5789,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z285,Z3322,(R Z7293 u16 16),Z285⟩,⟨Z1125,(R Z4735 u84 84),Z1125,Z1125⟩,⟨Z1878,(R (R Z5311 u60 60) u124 124),Z1878,Z1878⟩,⟨(R u113 Z2516 113),Z6056,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z403,Z3548,(R Z7452 u64 64),Z403⟩,⟨Z1287,Z4876,Z1287,Z1287⟩,⟨Z2049,(R Z5411 u84 84),Z2049,Z2049⟩,⟨(R u113 Z2713 113),Z6332,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z593,Z3762,(R Z7762 u64 64),Z593⟩,⟨Z1418,(R Z5064 u78 78),Z1418,Z1418⟩,⟨Z2205,Z5616,Z2205,Z2205⟩,⟨Z2859,(R Z6708 u64 64),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3153,Z7025,(R u65 Z130 65)⟩,⟨(R Z932 u84 84),(R Z4312 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),(R (R Z5825 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z315,Z3375,(R (R Z7331 u16 16) u64 64),Z315⟩,⟨(R u87 Z1177 87),(R Z4767 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1931 109),(R Z5352 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2549 113),Z6124,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z463,Z3613,Z7525,Z463⟩,⟨(R u30 Z1318 30),(R Z4912 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2065,(R Z5450 u22 22),Z2065,Z2065⟩,⟨Z2768,Z6404,Z2768,Z2768⟩⟩,⟨⟨Z617,Z3817,Z617,Z617⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2230 107),Z5658,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2879,(R Z6764 u16 16),Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u113 Z2934 113),Z6803,(R u65 Z23 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z3880,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u30 Z1535 30),(R Z5123 u78 78),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u107 Z2272 107),Z5710,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z3235 u31 31) u64 64),(R Z7176 u16 16),(R Z191 u84 84)⟩,⟨Z997,(R (R Z4541 u60 60) u124 124),Z997,Z997⟩,⟨Z1782,(R (R (R Z5219 u22 22) u60 60) u124 124),Z1782,Z1782⟩,⟨Z2476,(R (R Z5870 u60 60) u124 124),Z2476,Z2476⟩⟩,⟨⟨Z363,Z3454,(R Z7388 u16 16),Z363⟩,⟨Z1219,(R Z4797 u84 84),Z1219,Z1219⟩,⟨Z1981,(R Z5375 u84 84),Z1981,Z1981⟩,⟨(R u113 Z2605 113),Z6216,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3675,(R Z7642 u64 64),(R Z507 u78 78)⟩,⟨(R Z1355 u94 94),(R (R Z4988 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2091,(R Z5487 u22 22),Z2091,Z2091⟩,⟨(R Z2809 u23 23),(R Z6492 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2993 u124 124),Z6863,(R u1 Z40 1)⟩,⟨Z823,(R Z4138 u78 78),Z823,Z823⟩,⟨(R u95 (R u87 Z1609 87) 95),(R Z5144 u78 78),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u109 Z2315 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3305,Z7238,(R u65 Z237 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4698 u60 60) u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1853,Z5280,Z1853,Z1853⟩,⟨(R u49 Z2499 49),Z6008,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z388,Z3501,Z7429,Z388⟩,⟨Z1247,Z4859,Z1247,Z1247⟩,⟨Z2006,(R Z5398 u84 84),Z2006,Z2006⟩,⟨(R Z2677 u84 84),(R Z6288 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u107 Z556 107),Z3719,Z7695,(R u107 Z556 107)⟩,⟨Z1389,(R (R Z5039 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2155,(R (R Z5595 u60 60) u124 124),Z2155,Z2155⟩,⟨(R u87 Z2833 87),Z6648,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨Z87,(R u45 Z3117 45),(R Z6920 u16 16),Z87⟩,⟨Z898,(R (R Z4244 u60 60) u124 124),Z898,Z898⟩,⟨(R u95 Z1658 95),(R Z5167 u78 78),(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u45 Z2332 45),Z5797,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3328,(R Z7300 u16 16),(R Z294 u78 78)⟩,⟨Z1133,(R (R Z4752 u78 78) u84 84),Z1133,Z1133⟩,⟨Z1884,(R (R Z5321 u22 22) u84 84),Z1884,Z1884⟩,⟨(R u113 Z2521 113),Z6080,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3557,Z7476,(R u1 Z408 1)⟩,⟨Z1299,Z4885,Z1299,Z1299⟩,⟨Z2053,(R Z5417 u84 84),Z2053,Z2053⟩,⟨(R u113 Z2720 113),(R Z6348 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z602,Z3769,(R Z7829 u64 64),Z602⟩,⟨Z1425,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1425,Z1425⟩,⟨(R u43 Z2214 43),Z5630,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),Z6719,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨Z159,(R u30 Z3177 30),(R Z7064 u16 16),Z159⟩,⟨(R Z957 u23 23),(R Z4352 u22 22),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1748,(R Z5196 u84 84),Z1748,Z1748⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5835 u60 60) u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u87 Z329 87),Z3388,(R Z7338 u16 16),(R u87 Z329 87)⟩,⟨(R u95 (R u87 Z1182 87) 95),Z4772,(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z1950,(R Z5358 u84 84),Z1950,Z1950⟩,⟨(R u113 Z2553 113),Z6144,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z474,Z3617,(R Z7530 u64 64),Z474⟩,⟨Z1322,(R Z4919 u78 78),Z1322,Z1322⟩,⟨Z2069,(R Z5456 u22 22),Z2069,Z2069⟩,⟨Z2774,Z6428,Z2774,Z2774⟩⟩,⟨⟨(R u45 Z633 45),Z3826,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1475 30),(R (R Z5090 u22 22) u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2235 107),(R (R Z5669 u60 60) u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2884,(R Z6773 u16 16),Z2884,Z2884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2890,Z6781,(R u1 Z4 1)⟩,⟨(R u109 Z663 109),Z3845,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u95 Z1506 95),(R (R Z5096 u22 22) u78 78),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u107 Z2240 107),(R (R Z5684 u60 60) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z165,Z3198,Z7112,Z165⟩,⟨(R u87 Z979 87),(R (R Z4460 u60 60) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1769,(R Z5201 u84 84),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5847 u60 60) u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u87 Z336 87),Z3412,(R Z7351 u16 16),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),Z4783,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1962,(R Z5364 u84 84),Z1962,Z1962⟩,⟨(R u113 Z2558 113),Z6164,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z483,Z3633,(R Z7560 u64 64),Z483⟩,⟨Z1335,(R Z4941 u84 84),Z1335,Z1335⟩,⟨Z2080,(R Z5462 u22 22),Z2080,Z2080⟩,⟨Z2780,(R Z6448 u64 64),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2968 u60 60),Z6823,(R u65 Z28 65)⟩,⟨(R u95 Z764 95),Z3885,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u30 (R Z1545 u22 22) 30),(R Z5129 u78 78),(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u45 Z2300 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z200 1),(R u95 Z3246 95),(R Z7185 u16 16),(R u1 Z200 1)⟩,⟨Z1002,Z4568,Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R (R Z5244 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2483,(R Z5968 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R Z375 u16 16),Z3464,Z7398,(R Z375 u16 16)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z4809 u22 22),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z1987,(R Z5380 u84 84),Z1987,Z1987⟩,⟨(R u113 Z2617 113),(R Z6240 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3684,(R Z7672 u64 64),(R u43 Z519 43)⟩,⟨Z1362,Z5006,Z1362,Z1362⟩,⟨Z2096,(R Z5495 u22 22),Z2096,Z2096⟩,⟨Z2818,Z6528,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2999,(R Z6873 u64 64),(R u1 Z45 1)⟩,⟨Z828,(R (R (R Z4178 u60 60) u78 78) u124 124),Z828,Z828⟩,⟨(R u95 Z1614 95),(R Z5150 u78 78),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 Z2321 109),Z5772,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z262,(R Z3313 u124 124),(R Z7256 u64 64),Z262⟩,⟨(R u87 Z1072 87),Z4716,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1866,(R (R Z5295 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2509 113),(R Z6028 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z394,Z3521,Z7442,Z394⟩,⟨Z1276,Z4866,Z1276,Z1276⟩,⟨Z2021,(R Z5403 u84 84),Z2021,Z2021⟩,⟨(R u49 Z2682 49),Z6300,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3737,(R Z7753 u64 64),(R Z586 u16 16)⟩,⟨(R u95 Z1403 95),(R (R Z5054 u60 60) u124 124),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨Z2178,(R (R Z5605 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2844,Z6676,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u109 Z3139 109),(R (R Z6931 u16 16) u64 64),(R u1 Z104 1)⟩,⟨Z907,(R Z4280 u84 84),Z907,Z907⟩,⟨Z1669,(R Z5176 u78 78),Z1669,Z1669⟩,⟨(R u45 Z2337 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3351,(R Z7305 u16 16),(R Z299 u78 78)⟩,⟨(R Z1143 u94 94),(R Z4758 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1889,(R Z5342 u84 84),Z1889,Z1889⟩,⟨(R u49 Z2526 49),(R Z6097 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3583,Z7483,(R u65 Z437 65)⟩,⟨Z1306,(R (R Z4898 u60 60) u124 124),Z1306,Z1306⟩,⟨Z2058,(R Z5436 u22 22),Z2058,Z2058⟩,⟨Z2748,Z6376,Z2748,Z2748⟩⟩,⟨⟨Z608,Z3795,Z608,Z608⟩,⟨Z1442,(R (R Z5078 u78 78) u84 84),Z1442,Z1442⟩,⟨(R u43 Z2223 43),Z5645,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2871,Z6736,Z2871,Z2871⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u49 Z2898 49),Z6790,(R u1 Z9 1)⟩,⟨(R u30 Z677 30),Z3854,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1522 30),(R (R Z5100 u22 22) u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2244 43),(R (R Z5699 u60 60) u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z174,(R Z3207 u94 94),Z7155,Z174⟩,⟨Z990,(R (R Z4503 u60 60) u124 124),Z990,Z990⟩,⟨Z1774,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1774,Z1774⟩,⟨Z2446,(R (R Z5857 u60 60) u124 124),Z2446,Z2446⟩⟩,⟨⟨Z348,Z3418,(R (R Z7361 u16 16) u64 64),Z348⟩,⟨(R u95 (R u87 Z1191 87) 95),(R Z4790 u84 84),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z1966,(R Z5368 u84 84),Z1966,Z1966⟩,⟨(R u49 Z2579 49),Z6174,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z489,Z3641,Z7593,Z489⟩,⟨Z1342,(R Z4950 u84 84),Z1342,Z1342⟩,⟨Z2084,(R Z5477 u22 22),Z2084,Z2084⟩,⟨Z2784,Z6466,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2978,Z6833,(R u65 Z32 65)⟩,⟨Z810,(R (R Z4040 u60 60) u124 124),Z810,Z810⟩,⟨(R u95 Z1602 95),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u45 Z2308 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3292,Z7192,(R u65 Z221 65)⟩,⟨Z1006,Z4584,Z1006,Z1006⟩,⟨(R u107 Z1830 107),Z5256,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2490 49),Z5984,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z380,Z3489,Z7406,Z380⟩,⟨(R u87 Z1230 87),Z4828,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1991,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1991,Z1991⟩,⟨(R Z2650 u60 60),(R Z6256 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u43 Z531 43),Z3708,Z7676,(R u43 Z531 43)⟩,⟨Z1369,(R (R Z5018 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2100,(R Z5504 u22 22),Z2100,Z2100⟩,⟨(R u87 Z2823 87),Z6548,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u107 Z3041 107),(R Z6885 u16 16),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4191 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 (R u87 Z1618 87) 95),(R Z5156 u78 78),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u109 Z2325 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z276,Z3318,(R Z7286 u64 64),Z276⟩,⟨Z1093,(R (R Z4728 u60 60) u124 124),Z1093,Z1093⟩,⟨Z1875,(R (R Z5307 u60 60) u124 124),Z1875,Z1875⟩,⟨(R u113 Z2513 113),Z6044,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z399,Z3545,Z7449,Z399⟩,⟨Z1283,Z4871,Z1283,Z1283⟩,⟨Z2046,(R Z5408 u84 84),Z2046,Z2046⟩,⟨(R u49 Z2700 49),Z6312,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3759,(R Z7758 u64 64),(R Z590 u16 16)⟩,⟨Z1414,(R Z5060 u78 78),Z1414,Z1414⟩,⟨Z2202,Z5613,Z2202,Z2202⟩,⟨Z2852,Z6692,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z3147 109),(R Z6981 u64 64),(R u65 Z118 65)⟩,⟨Z929,(R (R (R Z4303 u60 60) u84 84) u124 124),Z929,Z929⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2357 109),Z5818,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z305,Z3359,(R Z7316 u16 16),Z305⟩,⟨(R Z1147 u94 94),(R Z4764 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1924 109),(R Z5348 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2530 49),Z6112,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z455,Z3601,Z7502,Z455⟩,⟨(R u30 Z1313 30),(R (R Z4906 u22 22) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2062,(R Z5441 u22 22),Z2062,Z2062⟩,⟨(R Z2760 u22 22),Z6392,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z614,Z3813,Z614,Z614⟩,⟨(R Z1462 u124 124),(R (R Z5082 u78 78) u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2227 107),(R (R Z5651 u60 60) u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2876,Z6754,Z2876,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2924 113),Z6800,(R u65 Z20 65)⟩,⟨Z724,Z3873,Z724,Z724⟩,⟨(R u30 Z1529 30),(R Z5119 u78 78),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u43 Z2251 43),(R (R Z5706 u60 60) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z188 u84 84),Z3211,(R Z7169 u64 64),(R Z188 u84 84)⟩,⟨Z994,Z4532,Z994,Z994⟩,⟨Z1779,(R Z5211 u22 22),Z1779,Z1779⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5866 u60 60) u124 124),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z357,Z3439,(R (R Z7382 u16 16) u64 64),Z357⟩,⟨(R u87 Z1197 87),(R Z4794 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1975,(R Z5372 u84 84),Z1975,Z1975⟩,⟨(R u113 Z2602 113),Z6190,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z3656,(R Z7622 u64 64),Z501⟩,⟨Z1349,(R (R (R Z4963 u22 22) u60 60) u124 124),Z1349,Z1349⟩,⟨Z2088,(R Z5484 u22 22),Z2088,Z2088⟩,⟨Z2792,Z6480,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2990,Z6845,(R u1 Z37 1)⟩,⟨Z820,(R (R Z4126 u78 78) u84 84),Z820,Z820⟩,⟨(R u95 (R u87 Z1606 87) 95),(R Z5140 u78 78),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u45 Z2312 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3299,(R Z7214 u64 64),(R u65 Z231 65)⟩,⟨Z1042,(R (R Z4640 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1849,(R (R Z5265 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2494 49),Z6005,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z384,Z3496,(R Z7422 u64 64),Z384⟩,⟨Z1241,(R (R Z4846 u60 60) u124 124),Z1241,Z1241⟩,⟨Z1995,(R Z5395 u84 84),Z1995,Z1995⟩,⟨Z2666,(R Z6278 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u107 Z548 107),Z3715,(R Z7687 u64 64),(R u107 Z548 107)⟩,⟨(R Z1386 u31 31),Z5031,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5508 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,Z6564,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3105,Z6905,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4214,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5163 u78 78),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2329,Z5791,Z2329,Z2329⟩⟩,⟨⟨Z286,Z3324,(R Z7295 u16 16),Z286⟩,⟨Z1127,Z4741,Z1127,Z1127⟩,⟨Z1879,(R (R Z5316 u22 22) u84 84),Z1879,Z1879⟩,⟨(R u113 Z2517 113),Z6060,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z404,Z3550,(R Z7473 u64 64),Z404⟩,⟨Z1290,Z4878,Z1290,Z1290⟩,⟨Z2050,(R (R (R Z5412 u60 60) u84 84) u124 124),Z2050,Z2050⟩,⟨(R u113 Z2714 113),Z6336,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z594,Z3763,Z7763,Z594⟩,⟨Z1419,(R Z5065 u78 78),Z1419,Z1419⟩,⟨Z2206,(R (R Z5622 u60 60) u124 124),Z2206,Z2206⟩,⟨(R Z2861 u64 64),(R Z6712 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3158,(R Z7026 u64 64),Z139⟩,⟨(R Z933 u84 84),(R Z4318 u22 22),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2363 109),Z5828,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z318,Z3376,(R Z7333 u16 16),Z318⟩,⟨(R u87 Z1178 87),(R Z4768 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1936 109),(R Z5353 u84 84),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2550 113),Z6128,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z466,Z3614,Z7526,Z466⟩,⟨(R u30 Z1319 30),(R Z4913 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2066,(R (R (R Z5451 u22 22) u60 60) u124 124),Z2066,Z2066⟩,⟨Z2769,Z6408,Z2769,Z2769⟩⟩,⟨⟨Z618,Z3818,Z618,Z618⟩,⟨Z1466,(R (R Z5086 u78 78) u84 84),Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R (R Z5660 u60 60) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2880,(R Z6766 u16 16),Z2880,Z2880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2937 113),(R Z6805 u64 64),(R u65 Z24 65)⟩,⟨(R (R Z749 u16 16) u31 31),Z3881,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u30 Z1538 30),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u107 Z2273 107),Z5712,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z3236 u31 31) u64 64),(R Z7177 u16 16),(R Z192 u84 84)⟩,⟨Z998,(R (R Z4542 u60 60) u124 124),Z998,Z998⟩,⟨Z1784,(R Z5220 u22 22),Z1784,Z1784⟩,⟨Z2478,(R (R Z5872 u60 60) u124 124),Z2478,Z2478⟩⟩,⟨⟨Z365,Z3458,(R Z7389 u16 16),Z365⟩,⟨Z1220,(R Z4798 u84 84),Z1220,Z1220⟩,⟨Z1982,(R Z5376 u84 84),Z1982,Z1982⟩,⟨(R u113 Z2612 113),Z6220,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3677,Z7646,(R Z508 u78 78)⟩,⟨(R Z1356 u94 94),Z4993,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2092,(R Z5490 u22 22),Z2092,Z2092⟩,⟨(R Z2810 u23 23),Z6496,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2994 u124 124),Z6869,(R u1 Z41 1)⟩,⟨(R Z824 u78 78),(R Z4148 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1610 95),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 Z2316 109),Z5759,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3306,Z7242,(R u65 Z239 65)⟩,⟨(R Z1067 u22 22),(R (R Z4700 u60 60) u124 124),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1858,(R (R Z5282 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2505 49),Z6012,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z390,Z3505,(R Z7433 u64 64),Z390⟩,⟨(R Z1253 u84 84),Z4861,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2012,(R Z5399 u84 84),Z2012,Z2012⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6289 u16 16) u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z3721,(R Z7696 u64 64),(R u107 Z558 107)⟩,⟨Z1390,Z5042,Z1390,Z1390⟩,⟨Z2174,Z5596,Z2174,Z2174⟩,⟨Z2834,(R Z6652 u64 64),Z2834,Z2834⟩⟩⟩,⟨⟨⟨Z88,(R u45 Z3119 45),(R Z6922 u16 16),Z88⟩,⟨Z899,Z4250,Z899,Z899⟩,⟨(R u95 Z1659 95),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u45 Z2333 45),Z5798,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3331,(R Z7301 u16 16),(R Z295 u78 78)⟩,⟨Z1134,(R (R Z4753 u22 22) u78 78),Z1134,Z1134⟩,⟨Z1885,(R (R Z5323 u22 22) u84 84),Z1885,Z1885⟩,⟨Z2522,Z6084,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z411 1),Z3572,(R Z7478 u64 64),(R u1 Z411 1)⟩,⟨Z1301,(R (R Z4886 u60 60) u124 124),Z1301,Z1301⟩,⟨Z2054,(R Z5431 u22 22),Z2054,Z2054⟩,⟨(R u113 Z2725 113),Z6352,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z603,Z3773,(R Z7836 u64 64),Z603⟩,⟨Z1427,(R Z5071 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2217 43),(R (R Z5635 u60 60) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2867,Z6721,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z160,(R Z3179 u64 64),(R Z7065 u16 16),Z160⟩,⟨(R Z958 u23 23),(R (R (R Z4357 u22 22) u60 60) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1754,(R Z5197 u84 84),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5836 u60 60) u124 124),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z331,Z3392,(R Z7339 u16 16),Z331⟩,⟨(R u95 (R u87 Z1183 87) 95),Z4773,(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z1953,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1953,Z1953⟩,⟨(R u113 Z2554 113),Z6148,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z475,Z3618,Z7552,Z475⟩,⟨(R u30 Z1324 30),(R Z4920 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2076,(R Z5457 u22 22),Z2076,Z2076⟩,⟨Z2775,Z6432,Z2775,Z2775⟩⟩,⟨⟨(R u45 Z634 45),Z3830,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1492 u31 31),(R (R Z5091 u22 22) u78 78),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u107 Z2236 107),Z5670,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2886,(R Z6774 u16 16),Z2886,Z2886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2891,Z6783,(R u1 Z5 1)⟩,⟨(R u109 Z664 109),Z3847,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u95 Z1507 95),(R (R Z5097 u22 22) u78 78),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u107 Z2241 107),(R (R Z5690 u60 60) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z166,Z3201,Z7131,Z166⟩,⟨(R u87 Z980 87),Z4476,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1770,(R Z5202 u84 84),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5850 u60 60) u124 124),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u87 Z342 87),Z3413,(R (R Z7352 u16 16) u64 64),(R u87 Z342 87)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R Z4787 u84 84),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1963,(R Z5365 u84 84),Z1963,Z1963⟩,⟨Z2574,(R Z6168 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z484,Z3635,Z7572,Z484⟩,⟨Z1336,(R Z4942 u84 84),Z1336,Z1336⟩,⟨Z2081,(R Z5463 u22 22),Z2081,Z2081⟩,⟨Z2781,Z6452,Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2970 u60 60),Z6824,(R u65 Z29 65)⟩,⟨Z772,Z3886,Z772,Z772⟩,⟨(R u95 Z1599 95),(R Z5130 u78 78),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u45 Z2301 45),(R (R Z5729 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z206 1),(R u95 Z3250 95),(R Z7186 u16 16),(R u1 Z206 1)⟩,⟨Z1003,Z4572,Z1003,Z1003⟩,⟨(R u107 Z1819 107),Z5249,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2484,Z5972,Z2484,Z2484⟩⟩,⟨⟨(R Z377 u16 16),Z3465,Z7399,(R Z377 u16 16)⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R (R Z4810 u22 22) u60 60) u124 124),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z1988,(R Z5381 u84 84),Z1988,Z1988⟩,⟨Z2626,(R Z6244 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u43 Z522 43),Z3686,Z7673,(R u43 Z522 43)⟩,⟨Z1363,(R (R Z5009 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2097,(R (R (R Z5496 u22 22) u60 60) u124 124),Z2097,Z2097⟩,⟨Z2819,(R Z6532 u64 64),Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u43 Z3011 43),Z6874,(R u65 Z62 65)⟩,⟨(R Z829 u78 78),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 (R u87 Z1615 87) 95),(R Z5151 u78 78),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u109 Z2322 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z268 u22 22),Z3314,Z7272,(R Z268 u22 22)⟩,⟨Z1077,(R (R Z4722 u60 60) u124 124),Z1077,Z1077⟩,⟨Z1867,Z5298,Z1867,Z1867⟩,⟨(R u113 Z2510 113),Z6032,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z396,Z3522,(R Z7443 u64 64),Z396⟩,⟨Z1278,Z4867,Z1278,Z1278⟩,⟨Z2022,(R (R (R Z5405 u60 60) u84 84) u124 124),Z2022,Z2022⟩,⟨(R u49 Z2688 49),Z6304,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3741,Z7754,(R Z587 u16 16)⟩,⟨(R u95 Z1404 95),(R (R Z5055 u60 60) u124 124),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨Z2180,Z5606,Z2180,Z2180⟩,⟨Z2846,Z6680,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3141 109),Z6940,(R u65 Z115 65)⟩,⟨(R Z908 u22 22),(R Z4296 u84 84),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1670,(R Z5178 u78 78),Z1670,Z1670⟩,⟨(R u45 Z2338 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3352,(R (R Z7306 u16 16) u64 64),Z300⟩,⟨Z1144,(R Z4759 u78 78),Z1144,Z1144⟩,⟨Z1890,(R Z5343 u84 84),Z1890,Z1890⟩,⟨(R u49 Z2527 49),(R Z6100 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3591,(R Z7485 u64 64),(R u65 Z440 65)⟩,⟨Z1307,(R (R Z4901 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2059,(R Z5438 u22 22),Z2059,Z2059⟩,⟨(R Z2756 u22 22),Z6380,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z611,Z3800,Z611,Z611⟩,⟨Z1445,(R (R Z5079 u78 78) u84 84),Z1445,Z1445⟩,⟨(R u43 Z2224 43),Z5646,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2873,Z6738,Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u49 Z2902 49),(R Z6792 u64 64),(R u1 Z12 1)⟩,⟨(R u30 Z679 30),Z3861,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1523 30),(R (R Z5101 u22 22) u78 78),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u43 Z2246 43),Z5700,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z176,(R Z3208 u94 94),Z7160,Z176⟩,⟨Z991,(R (R Z4504 u60 60) u124 124),Z991,Z991⟩,⟨Z1775,(R Z5206 u84 84),Z1775,Z1775⟩,⟨(R Z2456 u64 64),(R (R Z5860 u60 60) u124 124),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z353,Z3432,(R Z7377 u16 16),Z353⟩,⟨(R u95 (R u87 Z1192 87) 95),(R Z4791 u84 84),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z1967,(R Z5369 u84 84),Z1967,Z1967⟩,⟨(R u49 Z2587 49),Z6180,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z495,Z3652,Z7594,Z495⟩,⟨Z1343,(R Z4951 u84 84),Z1343,Z1343⟩,⟨Z2085,(R (R (R Z5478 u22 22) u60 60) u124 124),Z2085,Z2085⟩,⟨Z2786,Z6468,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2979,Z6842,(R u65 Z34 65)⟩,⟨Z811,(R Z4058 u84 84),Z811,Z811⟩,⟨(R u95 (R u87 Z1603 87) 95),(R Z5136 u78 78),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u45 Z2309 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3293,Z7196,(R u65 Z225 65)⟩,⟨Z1007,Z4588,Z1007,Z1007⟩,⟨Z1833,Z5257,Z1833,Z1833⟩,⟨(R u49 Z2491 49),Z5988,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z381,Z3491,Z7407,Z381⟩,⟨(R u87 Z1231 87),Z4830,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1992,(R Z5390 u84 84),Z1992,Z1992⟩,⟨Z2651,(R Z6268 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z542 107),Z3710,(R Z7677 u64 64),(R u107 Z542 107)⟩,⟨(R Z1383 u31 31),Z5019,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2101,(R Z5505 u22 22),Z2101,Z2101⟩,⟨Z2827,Z6552,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u107 Z3042 107),Z6889,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4192 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1621 95),(R Z5158 u78 78),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u109 Z2326 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z277,Z3320,(R Z7289 u64 64),Z277⟩,⟨Z1122,(R Z4733 u78 78),Z1122,Z1122⟩,⟨Z1876,Z5309,Z1876,Z1876⟩,⟨(R u113 Z2514 113),Z6048,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z400,Z3546,Z7450,Z400⟩,⟨Z1284,Z4872,Z1284,Z1284⟩,⟨Z2047,(R (R (R Z5409 u60 60) u84 84) u124 124),Z2047,Z2047⟩,⟨(R u113 Z2708 113),Z6324,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3760,Z7759,(R Z591 u16 16)⟩,⟨Z1415,(R Z5062 u78 78),Z1415,Z1415⟩,⟨Z2203,(R (R Z5614 u60 60) u124 124),Z2203,Z2203⟩,⟨Z2853,Z6696,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 Z3150 109),Z7023,(R u65 Z126 65)⟩,⟨(R Z930 u84 84),(R (R (R Z4304 u60 60) u84 84) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5185 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2358 109),Z5819,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z307,Z3372,(R (R Z7319 u16 16) u64 64),Z307⟩,⟨(R u87 Z1175 87),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1925 109),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2531 49),Z6116,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z459,Z3602,Z7507,Z459⟩,⟨(R u30 Z1314 30),(R Z4910 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2063,(R Z5442 u22 22),Z2063,Z2063⟩,⟨Z2762,Z6396,Z2762,Z2762⟩⟩,⟨⟨Z615,Z3814,Z615,Z615⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5083 u78 78) u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2228 107),Z5653,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2877,Z6758,Z2877,Z2877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2928 113),Z6801,(R u65 Z21 65)⟩,⟨(R Z746 u16 16),Z3875,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1531 30),(R Z5120 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2269 107),Z5707,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z189,Z3222,(R Z7173 u16 16),Z189⟩,⟨Z995,Z4536,Z995,Z995⟩,⟨Z1780,(R Z5214 u22 22),Z1780,Z1780⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5867 u60 60) u124 124),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z359,Z3451,(R Z7384 u16 16),Z359⟩,⟨Z1201,(R Z4795 u84 84),Z1201,Z1201⟩,⟨Z1976,(R Z5373 u84 84),Z1976,Z1976⟩,⟨(R u113 Z2603 113),Z6196,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z505,Z3671,(R Z7629 u64 64),Z505⟩,⟨Z1353,Z4980,Z1353,Z1353⟩,⟨Z2089,(R (R (R Z5485 u22 22) u60 60) u124 124),Z2089,Z2089⟩,⟨Z2795,Z6484,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2991,Z6846,(R u1 Z38 1)⟩,⟨Z821,(R (R Z4128 u78 78) u84 84),Z821,Z821⟩,⟨(R u95 (R u87 Z1607 87) 95),(R Z5141 u78 78),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u109 Z2313 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3300,(R Z7226 u64 64),(R u65 Z232 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4664 u60 60) u124 124),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1850,(R (R Z5274 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2495 49),Z6006,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z386,Z3498,Z7424,Z386⟩,⟨Z1242,Z4849,Z1242,Z1242⟩,⟨Z1996,(R Z5396 u84 84),Z1996,Z1996⟩,⟨(R Z2675 u124 124),(R Z6280 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z3716,Z7693,(R u107 Z551 107)⟩,⟨(R u95 Z1387 95),(R (R Z5033 u60 60) u124 124),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5587,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2831 87),(R Z6568 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u45 Z3108 45),(R Z6917 u16 16),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 Z1656 95),(R Z5164 u78 78),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R u45 Z2330 45),Z5792,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z289,Z3325,(R Z7296 u16 16),Z289⟩,⟨Z1128,(R (R Z4748 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1880,(R (R Z5317 u22 22) u84 84),Z1880,Z1880⟩,⟨(R u113 Z2518 113),Z6064,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z405,Z3553,Z7474,Z405⟩,⟨Z1292,Z4879,Z1292,Z1292⟩,⟨Z2051,(R (R (R Z5415 u60 60) u84 84) u124 124),Z2051,Z2051⟩,⟨(R u113 Z2718 113),Z6340,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z597,Z3764,Z7818,Z597⟩,⟨Z1421,(R Z5067 u78 78),Z1421,Z1421⟩,⟨(R u43 Z2212 43),Z5623,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),Z6713,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨Z141,(R u30 Z3165 30),(R Z7033 u64 64),Z141⟩,⟨Z934,(R Z4338 u22 22),Z934,Z934⟩,⟨Z1731,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1731,Z1731⟩,⟨(R Z2381 u78 78),(R (R Z5829 u60 60) u124 124),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z323 u23 23),Z3378,(R Z7336 u16 16),(R Z323 u23 23)⟩,⟨(R u95 (R u87 Z1179 87) 95),(R Z4769 u22 22),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z1939,(R Z5356 u84 84),Z1939,Z1939⟩,⟨(R u113 Z2551 113),Z6130,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z471,Z3615,Z7527,Z471⟩,⟨(R u30 Z1320 30),(R Z4915 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2067,(R Z5452 u22 22),Z2067,Z2067⟩,⟨Z2771,Z6412,Z2771,Z2771⟩⟩,⟨⟨(R u45 Z622 45),Z3823,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1471 30),(R (R Z5087 u78 78) u84 84),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2233 107),Z5661,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2881,(R Z6767 u16 16),Z2881,Z2881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2942,Z6808,(R u65 Z25 65)⟩,⟨(R u95 Z753 95),Z3882,(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z5125 u78 78),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u107 Z2275 107),Z5713,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R Z193 u84 84),(R Z3237 u31 31),(R Z7178 u16 16),(R Z193 u84 84)⟩,⟨Z999,(R (R Z4543 u60 60) u124 124),Z999,Z999⟩,⟨(R u43 Z1789 43),(R Z5221 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2480,Z5956,Z2480,Z2480⟩⟩,⟨⟨Z366,Z3460,(R (R Z7391 u16 16) u64 64),Z366⟩,⟨Z1221,(R Z4801 u22 22),Z1221,Z1221⟩,⟨Z1984,(R Z5377 u84 84),Z1984,Z1984⟩,⟨(R u113 Z2613 113),(R Z6232 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3680,Z7647,(R Z510 u78 78)⟩,⟨(R Z1358 u94 94),Z4994,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2093,(R (R (R Z5491 u22 22) u60 60) u124 124),Z2093,Z2093⟩,⟨(R Z2811 u23 23),Z6508,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2995 u124 124),Z6870,(R u1 Z42 1)⟩,⟨(R Z825 u78 78),(R Z4152 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 Z1611 95),(R Z5146 u78 78),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2317 109),(R (R Z5765 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z244,Z3310,Z7246,Z244⟩,⟨(R Z1068 u23 23),(R (R Z4712 u60 60) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1859,Z5287,Z1859,Z1859⟩,⟨(R u113 Z2506 113),Z6016,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z391,Z3506,Z7434,Z391⟩,⟨Z1254,Z4863,Z1254,Z1254⟩,⟨Z2017,(R (R (R Z5400 u60 60) u84 84) u124 124),Z2017,Z2017⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z6291 u16 16) u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z559,Z3724,Z7719,Z559⟩,⟨(R u95 Z1391 95),(R (R Z5044 u60 60) u124 124),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨Z2175,Z5597,Z2175,Z2175⟩,⟨Z2840,Z6660,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z3121 45),(R Z6926 u16 16),(R u1 Z89 1)⟩,⟨(R Z904 u22 22),Z4252,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u95 Z1660 95),(R Z5170 u78 78),(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u45 Z2334 45),Z5802,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z296,Z3337,(R Z7302 u16 16),Z296⟩,⟨Z1137,(R Z4755 u78 78),Z1137,Z1137⟩,⟨Z1886,(R (R (R (R Z5324 u22 22) u60 60) u84 84) u124 124),Z1886,Z1886⟩,⟨(R u49 Z2523 49),Z6088,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3575,Z7479,(R u1 Z414 1)⟩,⟨Z1302,(R (R Z4891 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2055,(R Z5432 u22 22),Z2055,Z2055⟩,⟨(R u113 Z2726 113),Z6356,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z604,Z3774,(R Z7841 u64 64),Z604⟩,⟨Z1430,(R (R Z5075 u78 78) u84 84),Z1430,Z1430⟩,⟨(R u43 Z2218 43),Z5636,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2868,Z6725,Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z161,Z3185,(R (R Z7067 u16 16) u64 64),Z161⟩,⟨(R Z959 u23 23),(R (R (R Z4358 u22 22) u60 60) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1755,(R Z5198 u84 84),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5840 u60 60) u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u87 Z332 87),Z3394,(R Z7341 u16 16),(R u87 Z332 87)⟩,⟨(R u87 Z1184 87),Z4774,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1955,(R Z5361 u84 84),Z1955,Z1955⟩,⟨(R u113 Z2555 113),Z6152,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z477,Z3619,(R Z7556 u64 64),Z477⟩,⟨(R u30 Z1325 30),(R Z4921 u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2077,(R Z5459 u22 22),Z2077,Z2077⟩,⟨Z2776,Z6436,Z2776,Z2776⟩⟩,⟨⟨(R u109 Z657 109),Z3831,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u95 Z1503 95),(R (R Z5093 u22 22) u78 78),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u107 Z2237 107),Z5675,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2887,(R Z6775 u16 16),Z2887,Z2887⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2892,Z6787,(R u1 Z7 1)⟩,⟨(R Z665 u78 78),Z3848,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1517 u94 94),(R (R Z5098 u22 22) u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2242,(R (R Z5695 u60 60) u124 124),Z2242,Z2242⟩⟩,⟨⟨Z167,Z3205,Z7133,Z167⟩,⟨(R u87 Z981 87),(R (R Z4501 u60 60) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1771,(R Z5203 u84 84),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5851 u60 60) u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z345 87),Z3415,(R Z7357 u16 16),(R u87 Z345 87)⟩,⟨(R u95 (R u87 Z1189 87) 95),(R Z4788 u84 84),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z1964,(R Z5366 u84 84),Z1964,Z1964⟩,⟨Z2575,(R Z6170 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z485,Z3637,(R Z7577 u64 64),Z485⟩,⟨Z1337,(R Z4947 u84 84),Z1337,Z1337⟩,⟨Z2082,(R (R (R Z5470 u22 22) u60 60) u124 124),Z2082,Z2082⟩,⟨Z2782,Z6454,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2971,(R Z6828 u64 64),(R u65 Z30 65)⟩,⟨Z808,(R Z3985 u84 84),Z808,Z808⟩,⟨(R u95 (R u87 Z1600 87) 95),(R Z5132 u78 78),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u45 Z2306 45),Z5730,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z3255 95),(R (R Z7187 u16 16) u64 64),(R u1 Z211 1)⟩,⟨Z1004,(R (R Z4578 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u107 Z1827 107),Z5250,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2485,Z5976,Z2485,Z2485⟩⟩,⟨⟨(R Z378 u16 16),Z3467,Z7401,(R Z378 u16 16)⟩,⟨(R Z1227 u22 22),(R Z4811 u22 22),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z1989,(R Z5383 u84 84),Z1989,Z1989⟩,⟨Z2628,(R Z6248 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z525 43),Z3688,Z7674,(R u43 Z525 43)⟩,⟨Z1364,Z5012,Z1364,Z1364⟩,⟨Z2098,(R (R (R Z5500 u22 22) u60 60) u124 124),Z2098,Z2098⟩,⟨(R u87 Z2820 87),Z6544,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u43 Z3018 43),Z6875,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 (R u87 Z1616 87) 95),(R Z5153 u78 78),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u109 Z2323 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3315 u124 124),Z7276,(R Z270 u22 22)⟩,⟨(R u87 Z1082 87),(R (R Z4724 u60 60) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1869,(R (R Z5300 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2511 113),Z6036,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z397,Z3524,Z7447,Z397⟩,⟨Z1279,Z4868,Z1279,Z1279⟩,⟨Z2043,(R Z5406 u84 84),Z2043,Z2043⟩,⟨(R u49 Z2693 49),Z6306,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3756,Z7755,(R Z588 u16 16)⟩,⟨Z1410,(R (R Z5057 u78 78) u84 84),Z1410,Z1410⟩,⟨Z2197,Z5610,Z2197,Z2197⟩,⟨Z2847,Z6684,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3143 109),Z6965,(R u65 Z116 65)⟩,⟨Z926,(R (R (R Z4301 u60 60) u84 84) u124 124),Z926,Z926⟩,⟨Z1671,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1671,Z1671⟩,⟨(R u45 Z2339 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z302,Z3353,(R Z7310 u16 16),Z302⟩,⟨(R Z1145 u94 94),(R Z4761 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 Z1892 45),(R Z5344 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2528 49),Z6104,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3598,(R Z7487 u64 64),(R u65 Z446 65)⟩,⟨(R u30 Z1308 30),(R (R Z4902 u60 60) u124 124),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2060,(R Z5439 u22 22),Z2060,Z2060⟩,⟨(R Z2757 u22 22),Z6384,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z612,Z3810,Z612,Z612⟩,⟨Z1451,(R (R Z5080 u78 78) u84 84),Z1451,Z1451⟩,⟨(R u43 Z2225 43),(R (R Z5647 u60 60) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2874,Z6742,Z2874,Z2874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u49 Z2911 49),Z6794,(R u1 Z18 1)⟩,⟨(R u30 Z688 30),Z3866,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1525 30),(R Z5116 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2247 43),(R (R Z5702 u60 60) u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z178,(R Z3209 u94 94),(R Z7162 u64 64),Z178⟩,⟨Z992,Z4516,Z992,Z992⟩,⟨Z1777,(R Z5207 u84 84),Z1777,Z1777⟩,⟨(R Z2457 u16 16),(R (R Z5861 u60 60) u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z354,Z3433,(R Z7379 u16 16),Z354⟩,⟨(R u87 Z1193 87),(R Z4792 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1969,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1969,Z1969⟩,⟨(R u49 Z2588 49),Z6184,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z499,Z3653,(R Z7617 u64 64),Z499⟩,⟨Z1347,(R Z4954 u22 22),Z1347,Z1347⟩,⟨Z2086,(R Z5480 u22 22),Z2086,Z2086⟩,⟨Z2787,Z6472,Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z35,Z2982,Z6843,Z35⟩,⟨Z812,(R Z4064 u22 22),Z812,Z812⟩,⟨(R u95 Z1604 95),(R Z5138 u78 78),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u45 Z2310 45),Z5745,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3294,Z7200,(R u65 Z226 65)⟩,⟨Z1008,Z4600,Z1008,Z1008⟩,⟨Z1837,Z5258,Z1837,Z1837⟩,⟨(R u49 Z2492 49),Z5990,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z382,Z3493,Z7408,Z382⟩,⟨(R u87 Z1235 87),(R (R Z4835 u60 60) u124 124),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1993,(R Z5392 u84 84),Z1993,Z1993⟩,⟨(R Z2652 u60 60),(R Z6272 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),Z3712,(R Z7681 u64 64),(R u107 Z545 107)⟩,⟨Z1384,Z5024,Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5506 u22 22) u60 60) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2828 87),Z6556,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u107 Z3045 107),Z6895,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4196 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,(R Z5160 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2327 109),Z5788,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z283,Z3321,(R Z7291 u64 64),Z283⟩,⟨Z1124,Z4734,Z1124,Z1124⟩,⟨Z1877,(R (R Z5310 u60 60) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2515 113),Z6052,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z402,Z3547,Z7451,Z402⟩,⟨Z1286,(R (R Z4873 u60 60) u124 124),Z1286,Z1286⟩,⟨Z2048,(R Z5410 u84 84),Z2048,Z2048⟩,⟨(R u113 Z2712 113),Z6328,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z592,Z3761,Z7760,Z592⟩,⟨Z1416,(R Z5063 u78 78),Z1416,Z1416⟩,⟨Z2204,Z5615,Z2204,Z2204⟩,⟨Z2856,(R Z6700 u64 64),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u109 Z3151 109),Z7024,(R u65 Z128 65)⟩,⟨(R Z931 u84 84),(R Z4307 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),(R (R Z5820 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z309,Z3373,(R Z7325 u16 16),Z309⟩,⟨(R u95 (R u87 Z1176 87) 95),(R Z4766 u78 78),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨(R u109 Z1930 109),(R Z5350 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2532 49),Z6120,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z460,Z3604,(R Z7511 u64 64),Z460⟩,⟨Z1316,(R Z4911 u78 78),Z1316,Z1316⟩,⟨Z2064,(R Z5446 u22 22),Z2064,Z2064⟩,⟨Z2764,(R Z6400 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5084 u78 78) u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2229 107),Z5655,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2878,(R Z6763 u64 64),Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2930 113),Z6802,(R u65 Z22 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z3878,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u30 Z1532 30),(R Z5122 u78 78),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u107 Z2270 107),Z5708,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z3234 u31 31) u64 64),(R Z7174 u16 16),(R Z190 u84 84)⟩,⟨Z996,Z4540,Z996,Z996⟩,⟨Z1781,(R Z5218 u22 22),Z1781,Z1781⟩,⟨Z2475,(R (R Z5869 u60 60) u124 124),Z2475,Z2475⟩⟩,⟨⟨Z360,Z3452,(R (R Z7387 u16 16) u64 64),Z360⟩,⟨Z1218,(R (R (R Z4796 u60 60) u84 84) u124 124),Z1218,Z1218⟩,⟨Z1979,(R Z5374 u84 84),Z1979,Z1979⟩,⟨(R u113 Z2604 113),Z6208,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3672,(R Z7631 u64 64),(R Z506 u78 78)⟩,⟨(R Z1354 u94 94),Z4981,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2090,(R Z5486 u22 22),Z2090,Z2090⟩,⟨Z2804,Z6488,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2992,(R Z6847 u64 64),(R u1 Z39 1)⟩,⟨Z822,(R (R Z4132 u22 22) u78 78),Z822,Z822⟩,⟨(R u95 Z1608 95),(R Z5143 u78 78),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 Z2314 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3304,(R Z7237 u64 64),(R u65 Z233 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4684 u60 60) u124 124),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1851,Z5275,Z1851,Z1851⟩,⟨(R u49 Z2496 49),Z6007,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z387,Z3500,Z7428,Z387⟩,⟨Z1243,(R (R Z4856 u60 60) u124 124),Z1243,Z1243⟩,⟨Z1997,(R Z5397 u84 84),Z1997,Z1997⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6284 u16 16),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u107 Z554 107),Z3718,Z7694,(R u107 Z554 107)⟩,⟨Z1388,Z5037,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5593,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2832 87),Z6640,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 Z3115 45),(R Z6918 u16 16),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4242 u60 60) u124 124),Z883,Z883⟩,⟨(R u95 Z1657 95),(R Z5166 u78 78),(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨(R u45 Z2331 45),(R (R Z5793 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z292,Z3326,(R Z7297 u16 16),Z292⟩,⟨Z1131,(R Z4751 u78 78),Z1131,Z1131⟩,⟨Z1882,(R (R Z5319 u22 22) u84 84),Z1882,Z1882⟩,⟨(R u113 Z2519 113),Z6076,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z406,Z3555,Z7475,Z406⟩,⟨Z1296,(R (R Z4880 u60 60) u124 124),Z1296,Z1296⟩,⟨Z2052,(R (R (R Z5416 u60 60) u84 84) u124 124),Z2052,Z2052⟩,⟨(R u113 Z2719 113),Z6344,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z599,Z3765,(R Z7822 u64 64),Z599⟩,⟨Z1424,(R Z5068 u78 78),Z1424,Z1424⟩,⟨(R u43 Z2213 43),(R (R Z5629 u60 60) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R Z6715 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨Z158,(R u30 Z3176 30),(R Z7063 u16 16),Z158⟩,⟨Z936,(R Z4340 u22 22),Z936,Z936⟩,⟨Z1742,(R Z5192 u78 78),Z1742,Z1742⟩,⟨Z2382,(R (R Z5832 u60 60) u124 124),Z2382,Z2382⟩⟩,⟨⟨Z328,Z3384,(R Z7337 u16 16),Z328⟩,⟨(R u87 Z1181 87),Z4771,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1943,(R Z5357 u84 84),Z1943,Z1943⟩,⟨(R u113 Z2552 113),Z6132,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z472,Z3616,Z7528,Z472⟩,⟨Z1321,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1321,Z1321⟩,⟨Z2068,(R Z5455 u22 22),Z2068,Z2068⟩,⟨Z2773,Z6424,Z2773,Z2773⟩⟩,⟨⟨(R u45 Z628 45),Z3825,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1474 30),(R (R Z5089 u22 22) u78 78),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2234 107),Z5662,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2883,(R Z6769 u16 16),Z2883,Z2883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2946,Z6812,(R u65 Z26 65)⟩,⟨(R u95 Z756 95),Z3883,(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u30 (R Z1541 u22 22) 30),(R Z5126 u78 78),(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨(R u107 Z2277 107),(R (R Z5714 u60 60) u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z194,Z3242,(R Z7183 u16 16),Z194⟩,⟨Z1000,(R (R Z4544 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u43 Z1792 43),Z5237,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2481,Z5960,Z2481,Z2481⟩⟩,⟨⟨Z369,Z3462,(R (R Z7394 u16 16) u64 64),Z369⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z4802 u22 22),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z1985,(R Z5378 u84 84),Z1985,Z1985⟩,⟨(R u113 Z2614 113),(R Z6234 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3682,(R Z7651 u64 64),(R Z511 u78 78)⟩,⟨(R Z1359 u94 94),(R (R Z4999 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2094,(R Z5492 u22 22),Z2094,Z2094⟩,⟨Z2815,Z6516,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2996 u124 124),Z6871,(R u1 Z43 1)⟩,⟨(R Z826 u78 78),(R Z4168 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 (R u87 Z1612 87) 95),(R Z5147 u78 78),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u109 Z2319 109),Z5769,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z247,(R Z3311 u124 124),(R Z7247 u64 64),Z247⟩,⟨(R u87 Z1070 87),Z4713,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1862,(R (R Z5289 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2507 113),Z6020,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z392,Z3517,Z7438,Z392⟩,⟨Z1255,Z4864,Z1255,Z1255⟩,⟨Z2018,(R Z5401 u84 84),Z2018,Z2018⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6292 u16 16) u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z565,Z3733,(R Z7732 u64 64),Z565⟩,⟨(R u95 Z1397 95),(R (R Z5048 u60 60) u124 124),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨Z2176,Z5598,Z2176,Z2176⟩,⟨Z2841,Z6664,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3134 109),(R Z6927 u16 16),(R u1 Z91 1)⟩,⟨(R Z905 u22 22),(R Z4268 u84 84),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u95 Z1661 95),(R Z5173 u78 78),(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨(R u45 Z2335 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3339,(R Z7303 u16 16),(R Z297 u78 78)⟩,⟨Z1140,(R Z4756 u78 78),Z1140,Z1140⟩,⟨Z1887,(R (R Z5325 u22 22) u84 84),Z1887,Z1887⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3578,Z7480,(R u1 Z423 1)⟩,⟨Z1304,Z4894,Z1304,Z1304⟩,⟨Z2056,(R Z5434 u22 22),Z2056,Z2056⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨Z605,Z3793,(R Z7845 u64 64),Z605⟩,⟨(R Z1439 u60 60),(R (R Z5076 u78 78) u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2221 43),(R (R Z5640 u60 60) u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2869,(R Z6730 u64 64),Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z162,Z3189,(R Z7081 u64 64),Z162⟩,⟨Z960,(R (R (R Z4360 u22 22) u60 60) u124 124),Z960,Z960⟩,⟨Z1756,(R Z5199 u84 84),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5843,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z334 87),Z3395,(R (R Z7342 u16 16) u64 64),(R u87 Z334 87)⟩,⟨(R u95 (R u87 Z1185 87) 95),Z4779,(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z1956,(R Z5362 u84 84),Z1956,Z1956⟩,⟨(R u113 Z2556 113),Z6156,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z478,Z3620,Z7557,Z478⟩,⟨(R u30 Z1326 30),(R (R Z4934 u60 60) u124 124),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2078,(R Z5460 u22 22),Z2078,Z2078⟩,⟨Z2777,Z6440,Z2777,Z2777⟩⟩,⟨⟨(R u109 Z659 109),Z3842,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u95 Z1504 95),(R (R Z5094 u22 22) u78 78),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u107 Z2238 107),(R (R Z5677 u60 60) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2888,(R (R Z6778 u16 16) u64 64),Z2888,Z2888⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36121 ok36121)
