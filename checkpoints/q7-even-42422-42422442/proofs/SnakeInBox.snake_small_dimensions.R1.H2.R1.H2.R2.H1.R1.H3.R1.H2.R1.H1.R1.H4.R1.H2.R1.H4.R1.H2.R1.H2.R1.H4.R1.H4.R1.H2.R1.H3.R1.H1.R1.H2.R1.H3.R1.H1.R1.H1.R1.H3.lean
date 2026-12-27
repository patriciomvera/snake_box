import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 6789194545579406164104) (lf 7084387480700872769566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 122607358148656) (lf 59928551710789) (lf 59928551710789)) (lf 15906726059)) (node (node (lf 7379382255801213173892) (lf 1135007172595253302) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030800529) (lf 14228488276) (lf 132503030800529) (lf 132503030800529)) (node (lf 9003002018649834406084) (lf 6493992579054663139336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577896691)) (node (node (lf 1220755) (lf 116559776448596) (lf 1220755) (lf 1220755)) (node (lf 12953526455) (lf 131954281152576) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 17181425726) (lf 1826971) (lf 1826971)) (lf 14020088513050675347548)) (node (node (lf 999903581552427150) (lf 6715371531134182948888) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738222010417) (lf 1004410478975811604) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 8560226106682844512324) (lf 1876069) (lf 1876069)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 138549069316126) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 1071979318806954034) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104396091597)) (node (node (lf 1187979) (lf 1080987066810892384) (lf 1187979) (lf 1187979)) (node (lf 8929061901273685835922) (lf 14227767342) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023641) (lf 1153018271159943182) (lf 2023641) (lf 2023641)) (lf 16980582645)) (node (node (lf 3691241495) (lf 1116992772810670134) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184553) (lf 131955086458956) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101305037) (lf 8560081973902582349860) (lf 15101305037) (lf 15101305037)) (lf 141303956250849)) (node (node (lf 11342749829) (lf 7527091320773662916632) (lf 11342749829) (lf 11342749829)) (node (lf 1630403) (lf 15570985064) (lf 1630403) (lf 1630403)) (lf 16443547845) (lf 3326259))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 7822338313941447966760) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 1044957721847988286) (lf 62128917192781) (lf 62128917192781)) (lf 131407344877774)) (node (node (lf 87420906365063) (lf 954846693550620696) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 8265060179407863906358) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 17181229094) (lf 5973385241) (lf 5973385241)) (lf 16577880247)) (node (node (lf 84628054252196339615170568) (lf 1008916277358231624) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998078618) (lf 1004392885984198664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 8707718980185845383210) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 1035927981128999074) (lf 7822338305145354944536) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302198343) (lf 1071979317867429924) (lf 5302198343) (lf 5302198343)) (lf 1908841) (lf 3522881))) (node (node (node (lf 1122313) (lf 107213927677976) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 918836590108311610) (lf 35737416622121) (lf 35737416622121)) (node (lf 8855378520966094717072) (lf 1071986467847127148) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507192074417)) (node (node (lf 14027202705) (lf 1134993977180651550) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 8265060181606887161914) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711884953) (lf 114361557975096) (lf 16711884953) (lf 16711884953)) (lf 9445854497302812360920)) (node (node (lf 1269899) (lf 14228258900) (lf 1269899) (lf 1269899)) (node (lf 34638576148511) (lf 1004396184921784334) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 1098979471933276216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 140752454991910) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803273) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3260771) (lf 155659) (lf 155659)) (node (lf 8560118009301034123400) (lf 9150449838557864919070) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249124497688531386436) (lf 1044951123838697520) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 9224444023324234301610)) (node (node (lf 1138699) (lf 918836589504331834) (lf 1138699) (lf 1138699)) (node (lf 1080961228892078224) (lf 16644407416) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9003002017000365523092) (lf 8560036922513145774088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 14295441557) (lf 105562780467246) (lf 14295441557) (lf 14295441557)) (node (lf 106115288719529) (lf 8265060189303468556360) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056395) (lf 134153572876356) (lf 2056395) (lf 2056395)) (lf 141304224719085)) (node (node (lf 417827) (lf 92369177608216) (lf 417827) (lf 417827)) (node (lf 106115691389105) (lf 14966620196) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258149) (lf 8781713142954398154832) (lf 7047258149) (lf 7047258149)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3309941) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 8264961092519480180776) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 1044957721445335096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298240007368016167116)) (node (node (lf 1417361) (lf 1135039058432458864) (lf 1417361) (lf 1417361)) (node (lf 12013838485) (lf 7084387493895012302902) (lf 12013838485) (lf 12013838485)) (node (lf 1728663) (lf 129752305074196) (lf 1728663) (lf 1728663)) (lf 16980549845)) (node (node (lf 12282175639) (lf 954865385248292922) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 9150593983432754987092) (lf 34638710399019) (lf 34638710399019)) (node (lf 16980353237) (lf 8707908128071660404772) (lf 16980353237) (lf 16980353237)) (lf 1157563659344281824)) (node (node (lf 8412490009117514285188) (lf 9297978751853001097240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734143692805) (lf 16376389748) (lf 46734143692805) (lf 46734143692805)) (lf 7449944167) (lf 3522871))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 113260972589096) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858284177) (lf 140752455188542) (lf 114912858284177) (lf 114912858284177)) (lf 62129856913457)) (node (node (lf 711647915559436422) (lf 1134990678645768216) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407855654) (lf 8855392018564662329398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901705) (lf 11811651632) (lf 8120901705) (lf 8120901705)) (lf 66528306077753)) (node (node (lf 828746454143238280) (lf 13422952520) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 173727132655674) (lf 1004403881100640264) (lf 173727132655674) (lf 173727132655674)) (node (lf 1585320401457315920) (lf 8707691961886615994416) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935)) (node (node (lf 1384489) (lf 112160387203096) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 1004399485067329574) (lf 13490512007) (lf 13490512007)) (lf 66528037642281) (lf 3408201))) (node (node (node (lf 92918464454791) (lf 1080953531370700830) (lf 92918464454791) (lf 92918464454791)) (node (lf 1369129474381430824) (lf 12886310976) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 696403) (lf 140753462091886) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 10134659219) (lf 900812294115098664) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 113262180548666) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 134152767569976) (lf 761883) (lf 761883)) (lf 9445854497302006923448)) (node (node (lf 12550627475) (lf 15033565280) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 122605076447246) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876163) (lf 8560226100085774745656) (lf 1876163) (lf 1876163)) (lf 3408159)) (node (node (lf 57727112224777) (lf 94568603566110) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 1004407181917274154) (lf 128107132035209) (lf 128107132035209)) (lf 9150666052579048063176) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 109961766567966) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13758980293) (lf 1071972721602969648) (lf 13758980293) (lf 13758980293)) (lf 68727060930637)) (node (node (lf 5033517067) (lf 13087752250) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357227327522) (lf 12214255662) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 679959) (lf 1153022668803866632) (lf 679959) (lf 679959)) (lf 68727329300565)) (node (node (lf 14295408773) (lf 138548129792046) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297257) (lf 9298239987019668127816) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 129757942218856) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 1466531) (lf 1080958478770372632) (lf 1466531) (lf 1466531)) (node (lf 106115624272048) (lf 14966718512) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852564517) (lf 1153055660864077932) (lf 7852564517) (lf 7852564517)) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 15906250925) (lf 7527109343968265453608) (lf 15906250925) (lf 15906250925)) (node (lf 44535523156041) (lf 122608297689148) (lf 44535523156041) (lf 44535523156041)) (lf 62129856700463)) (node (node (lf 1679533) (lf 16107724912) (lf 1679533) (lf 1679533)) (node (lf 16443187365) (lf 8264979114614571089974) (lf 16443187365) (lf 16443187365)) (node (lf 2023623) (lf 96768029491236) (lf 2023623) (lf 2023623)) (lf 8121147507)) (node (node (lf 12282224791) (lf 1135009370343440442) (lf 12282224791) (lf 12282224791)) (node (lf 67624059232299) (lf 138552693194836) (lf 67624059232299) (lf 67624059232299)) (node (lf 2072797) (lf 7010591501604692099110) (lf 2072797) (lf 2072797)) (lf 1157561459784024256)) (node (node (lf 88859811120685952419553314) (lf 8264979098121896673304) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747322053) (lf 1004393987374891044) (lf 117111747322053) (lf 117111747322053)) (lf 6912794663) (lf 3178813))) (node (node (node (lf 10134560903) (lf 92369916657704) (lf 10134560903) (lf 10134560903)) (node (lf 34637770743823) (lf 131952670539816) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085556937) (lf 1071972723750453328) (lf 123709085556937) (lf 123709085556937)) (lf 62129454063665)) (node (node (lf 927828394321764486) (lf 837756401773658142) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 17181311024) (lf 14564368585) (lf 14564368585)) (lf 13872496543862660726840)) (node (node (lf 972878684850667656) (lf 1117004867438575692) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 1044957718224109576) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 8707908134668730171440) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211529)) (node (node (lf 57727112241189) (lf 116558433779736) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 1004407181648838694) (lf 57729259986953) (lf 57729259986953)) (lf 108807456308923179341512744) (lf 3391821))) (node (node (node (lf 84122371432581) (lf 13087604776) (lf 84122371432581) (lf 84122371432581)) (node (lf 106114751766697) (lf 13423181896) (lf 106114751766697) (lf 106114751766697)) (node (lf 1990867) (lf 101164197019656) (lf 1990867) (lf 1990867)) (lf 141303419314385)) (node (node (lf 46730922074131) (lf 1008898685172187176) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772715033) (lf 8855446063959214129210) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 16375513148) (lf 614427) (lf 614427)) (lf 16980599027)) (node (node (lf 1302559) (lf 1135043455203901560) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 1044957718626762766) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892547) (lf 8781713129760258621496) (lf 1892547) (lf 1892547)) (lf 3522847)) (node (node (lf 57728185999369) (lf 864777994169073694) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 1062972119015325738) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150666052579047833768) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 1053944578930204834) (lf 116558836432926) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 61028331806735) (lf 1004403883919212594) (lf 61028331806735) (lf 61028331806735)) (lf 13429788193594314408012)) (node (node (lf 1663115) (lf 1080973874818842696) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 12482723886) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038938879508502) (lf 8707908112678497615880) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980549875)) (node (node (lf 2080579607) (lf 918834389206007862) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 8855392030659290234956) (lf 16711688377) (lf 16711688377)) (node (lf 6241820749) (lf 17181818990) (lf 6241820749) (lf 6241820749)) (lf 141304224751809)) (node (node (lf 10773348921001831055364) (lf 918817891967942680) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140750441873584) (lf 1728572) (lf 140750441873584) (lf 140750441873584)) (lf 15638241477) (lf 3195187))) (node (node (node (lf 1351813) (lf 3539321) (lf 1351813) (lf 1351813)) (node (lf 34637904994347) (lf 9297996775047603634216) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843434569) (lf 130856849883196) (lf 62127843434569) (lf 62127843434569)) (lf 1080995317913796814)) (node (node (lf 43432789794823) (lf 83572547764248) (lf 43432789794823) (lf 43432789794823)) (node (lf 134152768077988) (lf 7822320307239519846454) (lf 134152768077988) (lf 134152768077988)) (node (lf 1777753) (lf 129753378816036) (lf 1777753) (lf 1777753)) (lf 7986798647)) (node (node (lf 31337759285257) (lf 12886081600) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 138554572243056) (lf 105015911276715) (lf 105015911276715)) (node (lf 778271) (lf 1153018273038991402) (lf 778271) (lf 778271)) (lf 3195139)) (node (node (lf 100616656707719) (lf 7822320290746845429784) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 122606552842276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911015) (lf 3375425))) (node (node (node (lf 11208351879) (lf 1335440) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585063) (lf 1409070) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085524113) (lf 1071984268823871592) (lf 123709085524113) (lf 123709085524113)) (lf 132507192107241)) (node (node (lf 14026940559) (lf 954849992085504030) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841239) (lf 7527172404258653405242) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 17181327410) (lf 16711950553) (lf 16711950553)) (lf 141303956283577)) (node (node (lf 2080595979) (lf 1080977169931173966) (lf 2080595979) (lf 2080595979)) (node (lf 35738356211759) (lf 140752454746120) (lf 35738356211759) (lf 35738356211759)) (node (lf 876645) (lf 1062947375842558002) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 31338833174537) (lf 9298239960631389061144) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 1044957720237375526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789388489) (lf 3539277))) (node (node (node (lf 110511187435657) (lf 1597612) (lf 110511187435657) (lf 110511187435657)) (node (lf 132504104607917) (lf 13691617356) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726248130400632900) (lf 127552476479496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445818464106941382832)) (node (node (lf 10182981044251920580612) (lf 11275468840) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023593) (lf 109964048269376) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 127556100358206) (lf 1810635) (lf 1810635)) (lf 16846250171)) (node (node (lf 10551960982613777367054) (lf 8264852997332330070040) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 1004393986301149204) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 8560172060188781084734) (lf 1925283) (lf 1925283)) (lf 3260709)) (node (node (lf 101716168335497) (lf 7527091324072197799966) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634004080183119200394) (lf 950357389721616432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742763) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 8560118009301034123428) (lf 9297996769550045495326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928820162629) (lf 1004407182319927344) (lf 59928820162629) (lf 59928820162629)) (lf 16040943787)) (node (node (lf 7379454313395251101828) (lf 12215148598) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607889) (lf 15033794656) (lf 132504104607889) (lf 132504104607889)) (node (lf 8117540287063797563540) (lf 8560027915313891016712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846332147)) (node (node (lf 14295408787) (lf 123156846215264) (lf 14295408787) (lf 14295408787)) (node (lf 12416639145) (lf 136352327729216) (lf 12416639145) (lf 12416639145)) (node (lf 1728715) (lf 114362363281476) (lf 1728715) (lf 1728715)) (lf 14020088513050675216444)) (node (node (lf 303139) (lf 7379454317788934766616) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 1044957719029415956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1153049061109858372) (lf 7315726437) (lf 7315726437)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 11879686315) (lf 1116987276863143976) (lf 11879686315) (lf 11879686315)) (node (lf 114912858267791) (lf 140752455090226) (lf 114912858267791) (lf 114912858267791)) (lf 139104396091565)) (node (node (lf 1417355) (lf 1080987068958376032) (lf 1417355) (lf 1417355)) (node (lf 12416606373) (lf 15033172014) (lf 12416606373) (lf 12416606373)) (node (lf 1777815) (lf 1153022669206519822) (lf 1777815) (lf 1777815)) (lf 16712114405)) (node (node (lf 10268893331) (lf 1135007171320184886) (lf 10268893331) (lf 10268893331)) (node (lf 9150449853405433495704) (lf 136353133035596) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 16980386013) (lf 8707691955289546227748) (lf 16980386013) (lf 16980386013)) (lf 141303956250817)) (node (node (lf 15369314469) (lf 7600878297068635340824) (lf 15369314469) (lf 15369314469)) (node (lf 1663171) (lf 15571083368) (lf 1663171) (lf 1663171)) (lf 16443547813) (lf 3359031))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 8855355982071061905448) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192777) (lf 1062972120357503038) (lf 62128917192777) (lf 62128917192777)) (lf 1974385)) (node (node (lf 113810124972175) (lf 1008889889079164952) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772796967) (lf 112162400469046) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 101166478721066) (lf 6510288969) (lf 6510288969)) (lf 16577781943)) (node (node (lf 10330573028832560988168) (lf 1080973871396290632) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998013082) (lf 1004393985495842824) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738600517712) (lf 8707908131370195288106) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293443)) (node (node (lf 1035920284480454790) (lf 8265060162915189489688) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6912860231) (lf 140752454975524) (lf 6912860231) (lf 6912860231)) (lf 66527500755017) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 10200834072) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695688745) (lf 927843789363068986) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906966672) (lf 1071986468652433516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419363537)) (node (node (lf 936845489248256136) (lf 10604380190) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9076626847213796245654) (lf 8855355991966666555450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 127555697705016) (lf 761939) (lf 761939)) (lf 9445854497302812360888)) (node (node (lf 1532059) (lf 1080987065535823968) (lf 1532059) (lf 1532059)) (node (lf 34638576082975) (lf 1004399483456716814) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 8707718987882426777656) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 57727649128485) (lf 6715371534432717832222) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 1004399485335765034) (lf 114912455598217) (lf 114912455598217)) (lf 136905372803241) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034107016) (lf 9298023791147809767454) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249124504285802504266) (lf 1044957720908464176) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1941613)) (node (node (lf 2885804043) (lf 1080966172666970147) (lf 2885804043) (lf 2885804043)) (node (lf 1080969475564830864) (lf 16912842876) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 729159) (lf 6789194527430081380360) (lf 729159) (lf 729159)) (lf 68727597867123)) (node (node (lf 10268876933) (lf 109960827043886) (lf 10268876933) (lf 10268876933)) (node (lf 106115288719513) (lf 112163608428616) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 17181474884) (lf 1663131) (lf 1663131)) (lf 1153060609606975724)) (node (node (lf 1351843) (lf 819749700382408728) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 14966636582) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 8781713156148537688168) (lf 7852630117) (lf 7852630117)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 9297978760649094119464) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297806) (lf 1071979319209607224) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8855504637150434525356)) (node (node (lf 1679505) (lf 1135039060579942512) (lf 1679505) (lf 1679505)) (node (lf 16443138213) (lf 7379535399074901999670) (lf 16443138213) (lf 16443138213)) (node (lf 1827015) (lf 134150351650836) (lf 1827015) (lf 1827015)) (lf 16443547861)) (node (node (lf 10671546515) (lf 1008908580776837178) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487979) (lf 123159530176596) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810645) (lf 6789194543922755797030) (lf 1810645) (lf 1810645)) (lf 1157563659344281792)) (node (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 2097235) (lf 46734412128261) (lf 46734412128261)) (lf 7047274567) (lf 3211577))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 34637770743847) (lf 8265096200508301541416) (lf 34637770743847) (lf 34637770743847)) (node (lf 132506252353743) (lf 1062972120760156228) (lf 132506252353743) (lf 132506252353743)) (lf 62129856716849)) (node (node (lf 7600770206283894702214) (lf 10201727000) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855638) (lf 116560447045686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 104465416306736) (lf 5973286937) (lf 5973286937)) (lf 13872496543863466164312)) (node (node (lf 972861642219094152) (lf 927853683088670796) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1423205656265465914) (lf 122604673794056) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 141302345441489) (lf 8560145030894435418160) (lf 141302345441489) (lf 141302345441489)) (lf 3482023)) (node (node (lf 26940786663461) (lf 8265096191712208519192) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1004400584578973734) (lf 1646665) (lf 1646665)) (lf 62129453998121) (lf 3424585))) (node (node (node (lf 92919001325703) (lf 1080971123556745246) (lf 92919001325703) (lf 92919001325703)) (node (lf 11216124835161333678120) (lf 918844286689706056) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 679955) (lf 140753864745076) (lf 679955) (lf 679955)) (lf 141303419347153)) (node (node (lf 12013707411) (lf 918826692624613416) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 8265096210403906191418) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 17181376568) (lf 680011) (lf 680011)) (lf 9445854496202495295672)) (node (node (lf 12550627467) (lf 1117024658647875696) (lf 12550627467) (lf 12550627467)) (node (lf 106115691372703) (lf 1004407180038225934) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 1153035866164822072) (lf 1876131) (lf 1876131)) (lf 3440927)) (node (node (lf 31339370061833) (lf 900814494077878302) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769540) (lf 1004410480452206634) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052579048063144) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 102815948431499) (lf 112160789856286) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027432133) (lf 1071979318672736304) (lf 14027432133) (lf 14027432133)) (lf 68726792429645)) (node (node (lf 1171595) (lf 1080969474624847936) (lf 1171595) (lf 1171595)) (node (lf 11289920813158002606098) (lf 864793387331960878) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974919) (lf 7674728314962298044424) (lf 974919) (lf 974919)) (lf 13724936101522781798484)) (node (node (lf 1745045) (lf 1179694) (lf 1745045) (lf 1745045)) (node (lf 136901614297241) (lf 131954818023496) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321749) (lf 17181769832) (lf 6510321749) (lf 6510321749)) (lf 1153060609204256988)) (node (node (lf 1351717) (lf 11543969816) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 14966734898) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 6778560549) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 7822257249148155150376) (lf 15906218149) (lf 15906218149)) (node (lf 53331750412365) (lf 122608700391484) (lf 53331750412365) (lf 53331750412365)) (lf 13503521126143666995246)) (node (node (lf 918828891648376964) (lf 16912769148) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 16443187349) (lf 8855274924974350483510) (lf 16443187349) (lf 16443187349)) (node (lf 1630359) (lf 101166076067876) (lf 1630359) (lf 1630359)) (lf 8121147495)) (node (node (lf 12282159239) (lf 12483428410) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 131956428636256) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 8560118003799113007142) (lf 1826911) (lf 1826911)) (lf 9482761497348356702400)) (node (node (lf 88859811084653856798556166) (lf 8855274908481676066840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 1004399484933111844) (lf 117111478853765) (lf 117111478853765)) (lf 16040927463) (lf 3244349))) (node (node (node (lf 11208302727) (lf 123158389719136) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585067) (lf 136350717116456) (lf 61027123585067) (lf 61027123585067)) (node (lf 132506252353741) (lf 1071979320820219984) (lf 132506252353741) (lf 132506252353741)) (lf 13577312605488510795824)) (node (node (lf 927828394254614662) (lf 864777999537930270) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091735) (lf 136351656640566) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 101167015591986) (lf 16711885013) (lf 16711885013)) (lf 13872496542763149099064)) (node (node (lf 972878684850651272) (lf 1135019265948090444) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244535) (lf 1062972116733624328) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564942032) (lf 1153049059767681072) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293449)) (node (node (lf 31339370061863) (lf 9150593950447406153752) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 1004410480183771174) (lf 44535120437257) (lf 44535120437257)) (lf 136905372803303) (lf 3440973))) (node (node (node (lf 92919001325701) (lf 131952939393136) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390276241) (lf 954875282731991116) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728659) (lf 9127297032) (lf 1728659) (lf 1728659)) (lf 141303419314353)) (node (node (lf 46730922074117) (lf 1080956279210246184) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524279136297) (lf 123157785346106) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007643) (lf 2097212) (lf 1007643) (lf 1007643)) (lf 16980599019)) (node (node (lf 10551960965571011592206) (lf 16644178040) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565935583390) (lf 1062972117136277518) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892515) (lf 1062953972912341052) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 97318121824421) (lf 10603577374) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769480) (lf 1071979318270083114) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052578913616040) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 1053936882281627786) (lf 123155906297886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 1004407182454145074) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127639725)) (node (node (lf 11476787339) (lf 13691543628) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 12885426222) (lf 16308953267) (lf 16308953267)) (node (lf 1777875) (lf 1153049057083326472) (lf 1777875) (lf 1777875)) (lf 16443662549)) (node (node (lf 3691192343) (lf 954863186225037366) (lf 3691192343) (lf 3691192343)) (node (lf 12416524441) (lf 116561923440716) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 17181868148) (lf 8389369941) (lf 8389369941)) (lf 141304224686305)) (node (node (lf 10773348921001831055364) (lf 954846689523777560) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 1826876) (lf 565315) (lf 565315)) (lf 15638241445) (lf 3227955))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 26941189349391) (lf 102265856147496) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 17181696060) (lf 62128917192783) (lf 62128917192783)) (lf 131957436268774)) (node (node (lf 43433863667727) (lf 819738704729260056) (lf 43433863667727) (lf 43433863667727)) (node (lf 134152768077972) (lf 8855337975369133785142) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510288981) (lf 134151425392676) (lf 6510288981) (lf 6510288981)) (lf 16712130803)) (node (node (lf 10330428896601853558792) (lf 918844284810657864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610987) (lf 1004380791356112904) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843423) (lf 8707664936990316838954) (lf 1843423) (lf 1843423)) (lf 3227907)) (node (node (lf 127005875314855) (lf 8855337958876459368472) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 1004407181514620964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 3408193))) (node (node (node (lf 13355835527) (lf 1179715) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 918834391085056054) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178546321) (lf 1071984269629177960) (lf 132505178546321) (lf 132505178546321)) (lf 141303419363565)) (node (node (lf 114908697059465) (lf 1008893187614048286) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322675) (lf 8855337977568157040698) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101272217) (lf 12348522552) (lf 15101272217) (lf 15101272217)) (lf 141303956185305)) (node (node (lf 3959676955) (lf 1117005966950203470) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 14966439950) (lf 35738356211743) (lf 35738356211743)) (node (lf 942181) (lf 8707718984583891894322) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 57728185999399) (lf 131951596797976) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 1062972118746890278) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789388457) (lf 3359055))) (node (node (node (lf 110512261177481) (lf 837769597188259894) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030833297) (lf 13825835086) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762089264516544363790356) (lf 129751499767816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445818463007429755056)) (node (node (lf 1243039678052057092) (lf 11543904302) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023577) (lf 112163071557696) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056413) (lf 129755123646526) (lf 2056413) (lf 2056413)) (lf 1135045111048913082)) (node (node (lf 999886538786652302) (lf 8855148807692109463576) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356260921) (lf 1004396185324437524) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 8560226103384309628990) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 128104984289445) (lf 7822239229252087496734) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 1004400585250062384) (lf 1679437) (lf 1679437)) (lf 7449960491) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 8560081976655523119240) (lf 102265185058846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947140) (lf 950367285326413872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846250155)) (node (node (lf 7379454317793767399558) (lf 13087719478) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 864788446778294416) (lf 1117024660526923888) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9003002018649834406036) (lf 6494001586253917896712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662515)) (node (node (lf 10268876933) (lf 1409168) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 138551351017536) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 127556503011396) (lf 2056403) (lf 2056403)) (lf 14020088513050138345532)) (node (node (lf 319523) (lf 7822176175558769311768) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 1062972117538930708) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 8707908152260916215888) (lf 7852597349) (lf 7852597349)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 11544100904) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967695) (lf 122607895019576) (lf 131405666967695) (lf 131405666967695)) (lf 132507057627309)) (node (node (lf 1679499) (lf 15033720928) (lf 1679499) (lf 1679499)) (node (lf 12416606357) (lf 16107044910) (lf 12416606357) (lf 12416606357)) (node (lf 1728711) (lf 1153055654555844622) (lf 1728711) (lf 1728711)) (lf 16712114389)) (node (node (lf 10671562903) (lf 12214992950) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 138552156323916) (lf 1531963) (lf 1531963)) (node (lf 1843421) (lf 9002839860469435924516) (lf 1843421) (lf 1843421)) (lf 141303956119745)) (node (node (lf 11611185285) (lf 7822239225953552613400) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 15839518828) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 3424567))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994319) (lf 112161460944936) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 1071979319612260414) (lf 123709085573321) (lf 123709085573321)) (lf 62129856946281)) (node (node (lf 113810124955787) (lf 1080947483117223960) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930791) (lf 7822347328837284118582) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120967257) (lf 134151828045866) (lf 8120967257) (lf 8120967257)) (lf 2039929)) (node (node (lf 10330573028832560971784) (lf 1117002668415320136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126002723126591642) (lf 1004396184519131144) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 7674674293757002055728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3318163)) (node (node (lf 8486322021408760414342) (lf 8855355973274968883224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 1004396186532397094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500738633) (lf 3293509))) (node (node (node (lf 9740205152082650513412) (lf 10201096216) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446959) (lf 1080966176693944378) (lf 62126769446959) (lf 62126769446959)) (node (lf 8855446076609906933904) (lf 1099008066416705644) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 141303419363505)) (node (node (lf 1204243) (lf 92368640786472) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 112162668904506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 129754720993336) (lf 761931) (lf 761931)) (lf 9445854497302812229816)) (node (node (lf 10671579275) (lf 1117015862554853472) (lf 10671579275) (lf 10671579275)) (node (lf 34638307647519) (lf 1004400582968360974) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 8707746009480191049784) (lf 1925349) (lf 1925349)) (lf 3522841)) (node (node (lf 31338833158153) (lf 7379454321087469649950) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 1004403883382341674) (lf 128106595131529) (lf 128106595131529)) (lf 132506789159081) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 105563719991326) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124504285601153092) (lf 1062965522348212272) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 68726792478797)) (node (node (lf 5033287691) (lf 1080966172667043898) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 864791188308672558) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 8560081958509419560968) (lf 974937) (lf 974937)) (lf 68727597867109)) (node (node (lf 14295441557) (lf 116557896908846) (lf 14295441557) (lf 14295441557)) (node (lf 136902151184567) (lf 116561655005256) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056347) (lf 127557308317776) (lf 2056347) (lf 2056347)) (lf 1153060609606975708)) (node (node (lf 1368227) (lf 837764098891923480) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 14161362986) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693605) (lf 9003074085033454960744) (lf 7315693605) (lf 7315693605)) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092016033906830) (lf 1099000916973879352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298240007368015970476)) (node (node (lf 13758734481) (lf 16107462768) (lf 13758734481) (lf 13758734481)) (node (lf 16443138197) (lf 7527109351664846848054) (lf 16443138197) (lf 16443138197)) (node (lf 2023647) (lf 17181081620) (lf 2023647) (lf 2023647)) (lf 9298276040563618513108)) (node (node (lf 12282159251) (lf 1080966174814896186) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487963) (lf 131955623329876) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353229) (lf 8560081975002093977638) (lf 16980353229) (lf 16980353229)) (lf 1157563659344150720)) (node (node (lf 30239724216359) (lf 7527109335172172431384) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 2097363) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 3277113))) (node (node (node (lf 4764852231) (lf 107212585435160) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 116559507521576) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573265) (lf 1099000917779185732) (lf 123709085573265) (lf 123709085573265)) (lf 62129722695729)) (node (node (lf 927820697673220230) (lf 756691608480841758) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104703966975552176150) (lf 123157516910646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901657) (lf 127555160834096) (lf 8120901657) (lf 8120901657)) (lf 13872496543863466164280)) (node (node (lf 972878684850667668) (lf 1008918476381487180) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 173731159187514) (lf 1004407179635572744) (lf 173731159187514) (lf 173731159187514)) (node (lf 9445746397716005191888) (lf 8560226095687728234544) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3514795)) (node (node (lf 31338833174565) (lf 8855392002071987912728) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 1004403883113906214) (lf 40136939708425) (lf 40136939708425)) (lf 66527500509225) (lf 3457353))) (node (node (node (lf 110511187370119) (lf 819747494782369827) (lf 110511187370119) (lf 110511187370119)) (node (lf 1369155862660497448) (lf 1080973873275338824) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1745107) (lf 90169080578056) (lf 1745107) (lf 1745107)) (lf 141303419347121)) (node (node (lf 7748434236364146507923) (lf 927833891879370792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 8855392020763685584954) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 12751192124) (lf 679963) (lf 679963)) (lf 2056315)) (node (node (lf 1269909) (lf 1135039057157390448) (lf 1269909) (lf 1269909)) (node (lf 105015911309471) (lf 1004410478573158414) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 8707908139066776682552) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 57728186064937) (lf 918828892587393054) (lf 57728186064937) (lf 57728186064937)) (node (lf 7969930299079227113608) (lf 1004417077522071594) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855486620552901755048) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 7822347315643144585246) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906513101) (lf 1099000916437008432) (lf 15906513101) (lf 15906513101)) (lf 13429788193594314408036)) (node (node (lf 1269899) (lf 1135012670153392192) (lf 1269899) (lf 1269899)) (node (lf 11289920815357025861650) (lf 1080966172666970158) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 581655) (lf 8560172030501967134728) (lf 581655) (lf 581655)) (lf 139104933028083)) (node (node (lf 14295408773) (lf 837769595913191478) (lf 14295408773) (lf 14295408773)) (node (lf 12953526441) (lf 138551887888456) (lf 12953526441) (lf 12953526441)) (node (lf 6510321741) (lf 134156257230956) (lf 6510321741) (lf 6510321741)) (lf 141304224751857)) (node (node (lf 1315073083908046852) (lf 837753097467314200) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 140750441922744) (lf 14161477688) (lf 140750441922744) (lf 140750441922744)) (lf 15906709733) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 8264979106917989695528) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434573) (lf 127558314950716) (lf 62127843434573) (lf 62127843434573)) (lf 110620845065368920025317422)) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 16443023509) (lf 102266795671606) (lf 16443023509) (lf 16443023509)) (node (lf 2023575) (lf 11006345252) (lf 2023575) (lf 2023575)) (lf 8121147447)) (node (node (lf 1253401) (lf 918839886764146752) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 136354475212896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 8560226090190170095654) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 88859811120682653817520134) (lf 102264782405656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 1004400584444756004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577798375) (lf 3277117))) (node (node (node (lf 13355786375) (lf 131951059927075) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810447) (lf 138549740404776) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556881) (lf 1062977069569114216) (lf 123709085556881) (lf 123709085556881)) (lf 13577312605488242360368)) (node (node (lf 9731956873) (lf 900806796556959774) (lf 9731956873) (lf 9731956873)) (node (lf 135802505339063) (lf 138550679928886) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368537) (lf 11945869362) (lf 14564368537) (lf 14564368537)) (lf 141303956300009)) (node (node (lf 1269787) (lf 13691387980) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 1071979315988381704) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564909264) (lf 1153052358302613552) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244303)) (node (node (lf 26940786663433) (lf 9298167903037351002136) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 950373881725190182) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915945) (lf 3457357))) (node (node (node (lf 110511187370117) (lf 131954482970736) (lf 110511187370117) (lf 110511187370117)) (node (lf 132503030833321) (lf 1008918478260535372) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 104462731952136) (lf 1744981) (lf 1744981)) (lf 132506789224625)) (node (node (lf 1243006692703223812) (lf 1116985076229275688) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136281) (lf 131953878499386) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608356753915930) (lf 107764890763326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980598971)) (node (node (lf 10551960982613777399830) (lf 16912613500) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565935550622) (lf 1071979316391034894) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 1062977062656868412) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 97318121824393) (lf 6863008537417445982238) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443753096) (lf 1099000916034355242) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976939) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 8633913990596238000266) (lf 131951999451166) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100948774286038799349235726) (lf 1004410480989077554) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104396091621)) (node (node (lf 13624270987) (lf 13691805772) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 13690830894) (lf 12550824083) (lf 12550824083)) (node (lf 1827033) (lf 104463134605326) (lf 1827033) (lf 1827033)) (lf 139104933028069)) (node (node (lf 2080563219) (lf 1008906381753581622) (lf 2080563219) (lf 2080563219)) (node (lf 16711622825) (lf 123158993305676) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 6494001601647080685604) (lf 8389369933) (lf 8389369933)) (lf 141304224686273)) (node (node (lf 1315106069256880132) (lf 6863008534118911098904) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 581699) (lf 14966833214) (lf 581699) (lf 581699)) (lf 16443613413) (lf 3277107))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060971) (lf 8265042157312772997160) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750395977) (lf 1004410481794383934) (lf 53331750395977) (lf 53331750395977)) (lf 131957436268750)) (node (node (lf 9961593105863866925062) (lf 837753103238774808) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134152365310100) (lf 109963377180726) (lf 134152365310100) (lf 134152365310100)) (node (lf 5973385289) (lf 17181212708) (lf 5973385289) (lf 5973385289)) (lf 16712130791)) (node (node (lf 10330573011789929414664) (lf 927851484065415240) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855786745484361882) (lf 1004384089891045384) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 8707691958588081111082) (lf 1827023) (lf 1827023)) (lf 3252619)) (node (node (lf 127005875298439) (lf 9298059816646293913624) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 1044957720103157796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 3440961))) (node (node (node (lf 11208417415) (lf 1597584) (lf 11208417415) (lf 11208417415)) (node (lf 61027123585039) (lf 1080963977670688822) (lf 61027123585039) (lf 61027123585039)) (node (lf 132506252353681) (lf 1099005867393450088) (lf 132506252353681) (lf 132506252353681)) (lf 132507192107185)) (node (node (lf 11879456905) (lf 1080950781652107294) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 109963645616186) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 104465953177656) (lf 16711885001) (lf 16711885001)) (lf 141303956185273)) (node (node (lf 1302683) (lf 13825605710) (lf 1302683) (lf 1302683)) (node (lf 35738356146207) (lf 1004392886386851854) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 8707908135768241799218) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 57727112241161) (lf 9298275989428408090648) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 1071979318001647654) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136904835899561) (lf 3457359))) (node (node (node (lf 110512261243017) (lf 927841589735833654) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751733905) (lf 1008922876307046484) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726248130400632852) (lf 17180983304) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1990771)) (node (node (lf 10268876947) (lf 102266125287482) (lf 10268876947) (lf 10268876947)) (node (lf 66524279021593) (lf 113262583201856) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 130854635290686) (lf 1810587) (lf 1810587)) (lf 2072701)) (node (node (lf 999903581552459926) (lf 9297870665461944008728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356260913) (lf 1004399483859370004) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 8707908142365311565886) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 128104447385737) (lf 9297978755151535980574) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921925) (lf 950360688256548912) (lf 44535388921925) (lf 44535388921925)) (lf 16040960235) (lf 3408225))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (node (lf 8560118005452542083208) (lf 7822284265248361283614) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249052440094493458500) (lf 1004410480854859824) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 15772246187)) (node (node (lf 7379454317793767399556) (lf 864793393975787578) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1080969475564863656) (lf 16107536496) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9002984002601856041108) (lf 6789149491433807593480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056519836713138)) (node (node (lf 1253525) (lf 100065222246446) (lf 1253525) (lf 1253525)) (node (lf 16711622839) (lf 7600977402648716738632) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 129755526299716) (lf 1728667) (lf 1728667)) (lf 141304224768237)) (node (node (lf 352291) (lf 8855193843688383250456) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 140752454844436) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 8781695128555888640080) (lf 7047258181) (lf 7047258181)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3195253) (lf 2483101701) (lf 2483101701)) (node (lf 11611234469) (lf 11274666024) (lf 11611234469) (lf 11611234469)) (node (lf 113813078204559) (lf 1004407182856798264) (lf 113813078204559) (lf 113813078204559)) (lf 139104127590573)) (node (node (lf 1187973) (lf 15033983072) (lf 1187973) (lf 1187973)) (node (lf 16443187379) (lf 16912449582) (lf 16443187379) (lf 16443187379)) (node (lf 2023635) (lf 9932603412) (lf 2023635) (lf 2023635)) (lf 16980549861)) (node (node (lf 10268893319) (lf 918836588229263418) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399027) (lf 8855446078252865290324) (lf 34638710399027) (lf 34638710399027)) (node (lf 14832804045) (lf 1153035864822644772) (lf 14832804045) (lf 14832804045)) (lf 141303419248833)) (node (node (lf 15369347237) (lf 8264961083723387158552) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 15973736558) (lf 46734412161093) (lf 46734412161093)) (lf 1892455) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 61027123601455) (lf 8265069178910537269288) (lf 61027123601455) (lf 61027123601455)) (node (lf 132505178595529) (lf 1099000917376532542) (lf 132505178595529) (lf 132505178595529)) (lf 62129856946225)) (node (node (lf 113810124955783) (lf 1116976280136253464) (lf 113810124955783) (lf 113810124955783)) (node (lf 93694038668630720082395158) (lf 8265096208204882935862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288921) (lf 101166881374256) (lf 6510288921) (lf 6510288921)) (lf 66528440393833)) (node (node (lf 101715094462601) (lf 1135017066924834888) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 1004399483054063624) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585320401457348696) (lf 8560118009296671146032) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326211)) (node (node (lf 1035927981061849222) (lf 9298077831044803428376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 950356289538883622) (lf 13893181639) (lf 13893181639)) (lf 66528037642313) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 94568940027934) (lf 84122371432583) (lf 84122371432583)) (node (lf 62126769446953) (lf 12483657786) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609772716176) (lf 140753327874156) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419347177)) (node (node (lf 3422724115) (lf 819747500822282280) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 9298086856935755857978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 130854232637496) (lf 1007709) (lf 1007709)) (lf 9187586568371679461560)) (node (node (lf 12550660251) (lf 1135030261064368224) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405495) (lf 1004403881503293454) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990885) (lf 9002893914660080746552) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 57728185999397) (lf 92369580261406) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 122606955495466) (lf 128107668971721) (lf 128107668971721)) (lf 136904835670185) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 10994736881380318601250) (lf 9298059819944828796958) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12249124504285802504260) (lf 1062972119417978928) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 68727060930661)) (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (node (lf 11289668611578869858322) (lf 1008906378532012078) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 729111) (lf 8560117987306438590472) (lf 729111) (lf 729111)) (lf 68727597867093)) (node (node (lf 1220741) (lf 131951059927086) (lf 1220741) (lf 1220741)) (node (lf 101717107875993) (lf 8855446071655795523656) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956932425629850) (lf 17181573200) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1153060609606910172)) (node (node (lf 1400995) (lf 918828892184739864) (lf 1400995) (lf 1400995)) (node (lf 141300197695665) (lf 14966669354) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 1153051262549065832) (lf 7852564549) (lf 7852564549)) (lf 3326251))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (node (lf 130304007577765) (lf 7379535391378320605224) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 140752455139384) (lf 1712209) (lf 1712209)) (lf 9298240007367613317292)) (node (node (lf 1417349) (lf 16107044931) (lf 1417349) (lf 1417349)) (node (lf 12416491669) (lf 7822257256844736544822) (lf 12416491669) (lf 12416491669)) (node (lf 1826967) (lf 8707691946493453205524) (lf 1826967) (lf 1826967)) (lf 2023543)) (node (node (lf 10671546503) (lf 1116994971833925690) (lf 10671546503) (lf 10671546503)) (node (lf 67624059232307) (lf 9298276022413756923988) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810637) (lf 1153018272770555942) (lf 1810637) (lf 1810637)) (lf 1157563658807279808)) (node (node (lf 88858040197222780681601030) (lf 7822257240352062128152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 2097375) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927719) (lf 3359035))) (node (node (node (lf 9597689991) (lf 89620802043934) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 123156577386536) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178595473) (lf 1062972121565462608) (lf 132505178595473) (lf 132505178595473)) (lf 62129722499121)) (node (node (lf 927828394321764490) (lf 819742003264143390) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93696104730989123407757334) (lf 9298239977124063477814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 134152230699056) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466033208)) (node (node (lf 7969822186296669536392) (lf 1080976070419546188) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 173731159212093) (lf 1004417075240370184) (lf 173731159212093) (lf 173731159212093)) (node (lf 1013431976714764496) (lf 8707800048277673082928) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3547567)) (node (node (lf 22542605918217) (lf 9150539907251877609496) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 122606687060006) (lf 57729796874311) (lf 57729796874311)) (lf 108807751488355205487820840) (lf 3375437))) (node (node (node (lf 110512261111943) (lf 1008898686447255592) (lf 110512261111943) (lf 110512261111943)) (node (lf 1369155863667154984) (lf 1117002670294368328) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1728707) (lf 96766150443016) (lf 1728707) (lf 1728707)) (lf 132507057660081)) (node (node (lf 1220629) (lf 954855489643642920) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 116560715481146) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 15570108476) (lf 1007691) (lf 1007691)) (lf 8389615675)) (node (node (lf 14765211796) (lf 16107307120) (lf 14765211796) (lf 14765211796)) (node (lf 105565935583414) (lf 1004417075643023374) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990887) (lf 1153049060304551992) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 57727649128457) (lf 11544018974) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560226109437932765320) (lf 1044957720505810986) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150634525732254580904) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 837764100167843978) (lf 8855392005370522796062) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15906480325) (lf 140752455073840) (lf 15906480325) (lf 15906480325)) (lf 13429734148749317144652)) (node (node (lf 1400971) (lf 1080973872671359048) (lf 1400971) (lf 1400971)) (node (lf 12550856883) (lf 1135009369000722478) (lf 12550856883) (lf 12550856883)) (node (lf 974871) (lf 1153029265873731592) (lf 974871) (lf 974871)) (lf 16712114419)) (node (node (lf 1237015) (lf 900819990696493110) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 8265096220299510841420) (lf 12953526425) (lf 12953526425)) (node (lf 8389402717) (lf 17181802604) (lf 8389402717) (lf 8389402717)) (lf 141304224751841)) (node (node (lf 1315106069458231330) (lf 900803493190025240) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 140750441922736) (lf 14966784056) (lf 140750441922736) (lf 140750441922736)) (lf 16443580645) (lf 3162419))) (node (node (node (lf 1220741) (lf 3506553) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 8855274917277769089064) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412361) (lf 129757338239036) (lf 53331750412361) (lf 53331750412361)) (lf 13503521126143666798638)) (node (node (lf 25840603750407) (lf 711652313672171544) (lf 25840603750407) (lf 25840603750407)) (node (lf 101167016476820) (lf 105565330604086) (lf 101167016476820) (lf 101167016476820)) (node (lf 9076798002143725928598) (lf 127554355527716) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 7986896951)) (node (node (lf 13745439023113) (lf 1116998270368809024) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 138553498501216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1153035864956862502) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 88859811120685952352403462) (lf 7600959361861928157208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 1004403882979688484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257831) (lf 3350935))) (node (node (node (lf 10134610055) (lf 1179683) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 102266124582958) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353737) (lf 1062977070374420584) (lf 132506252353737) (lf 132506252353737)) (lf 13577312604388730732592)) (node (node (lf 11879456911) (lf 918821195066474526) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841255) (lf 105565599039546) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272265) (lf 127555295051826) (lf 15101272265) (lf 15101272265)) (lf 141303956283625)) (node (node (lf 2080595987) (lf 1008919575893114958) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244511) (lf 1099000913752653832) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 8707691962986127622194) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 57727649128487) (lf 123155503644696) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 1004417077253636134) (lf 57729796874249) (lf 57729796874249)) (lf 128108608430249) (lf 3490125))) (node (node (node (lf 92919001391241) (lf 1409187) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751766673) (lf 1080976072298594380) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 114358336749576) (lf 64327135043605) (lf 64327135043605)) (lf 141303419117745)) (node (node (lf 1243039678253408274) (lf 1134999474738790440) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 35737953443865) (lf 138550948364346) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 114361960628286) (lf 1827037) (lf 1827037)) (lf 16846315707)) (node (node (lf 10551960982613777399822) (lf 774706007527112728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015844192414) (lf 140752454795278) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925315) (lf 140753058463804) (lf 1925315) (lf 1925315)) (lf 3227941)) (node (node (lf 128104984289447) (lf 7084369466302363254814) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302231115) (lf 140752455024682) (lf 5302231115) (lf 5302231115)) (lf 7315742795) (lf 3440987)))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 136350046027806) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465358) (lf 1044957721042681906) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057823917)) (node (node (lf 13624500363) (lf 14228676692) (lf 13624500363) (lf 13624500363)) (node (lf 16308986035) (lf 1008922871206674478) (lf 16308986035) (lf 16308986035)) (node (lf 1777863) (lf 8781397854696597929998) (lf 1777863) (lf 1777863)) (lf 139104933028053)) (node (node (lf 2080563207) (lf 1080963975791640630) (lf 2080563207) (lf 2080563207)) (node (lf 16711622809) (lf 9298239989218691383372) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 8560036937906308562980) (lf 15101305045) (lf 15101305045)) (lf 141304224555201)) (node (node (lf 11611218085) (lf 7379517368183718068248) (lf 11611218085) (lf 11611218085)) (node (lf 1614019) (lf 14966980688) (lf 1614019) (lf 1614019)) (lf 15906676933) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 34637904994343) (lf 109962437656616) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418185) (lf 1004417078864248894) (lf 62127843418185) (lf 62127843418185)) (lf 131957436235982)) (node (node (lf 87420906365067) (lf 918817896531591192) (lf 87420906365067) (lf 87420906365067)) (node (lf 134152767963284) (lf 7822338321638029361206) (lf 134152767963284) (lf 134152767963284)) (node (lf 8120901717) (lf 104464745218086) (lf 8120901717) (lf 8120901717)) (lf 16712130743)) (node (node (lf 10330573028832560988180) (lf 954873081829687368) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372998078634) (lf 14966390792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826975) (lf 1062942977796046890) (lf 1826975) (lf 1826975)) (lf 3260675)) (node (node (lf 819747502366670982) (lf 109961363914776) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 1062972118612672548) (lf 1630279) (lf 1630279)) (lf 9076870068535266164902) (lf 3506497))) (node (node (node (lf 13356032135) (lf 94568939978776) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 12215222326) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966728) (lf 140753059438696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 141303419363561)) (node (node (lf 14026940553) (lf 1116979578671136798) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 7822338323837052616762) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 107764488110136) (lf 14564270233) (lf 14564270233)) (lf 136904835801273)) (node (node (lf 1269907) (lf 1008922874427998292) (lf 1269907) (lf 1269907)) (node (lf 34638576148527) (lf 1004393985898496014) (lf 34638576148527) (lf 34638576148527)) (node (lf 942187) (lf 1062950674377441336) (lf 942187) (lf 942187)) (lf 3408153)) (node (node (lf 31339370061861) (lf 136349643374616) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614661) (lf 1099000915765919782) (lf 114912455614661) (lf 114912455614661)) (lf 128108474212521) (lf 3490127))) (node (node (node (lf 6198790635083801870468) (lf 1080963977066709046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607913) (lf 1080980470345105492) (lf 132504104607913) (lf 132504104607913)) (node (lf 134704470204565) (lf 6125057697579801018376) (lf 134704470204565) (lf 134704470204565)) (lf 7852679219)) (node (node (lf 10268876947) (lf 113261241565262) (lf 10268876947) (lf 10268876947)) (node (lf 11511056563710617518104) (lf 116561118134336) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2056415) (lf 134153170223166) (lf 2056415) (lf 2056415)) (lf 68727329366077)) (node (node (lf 999903581552459918) (lf 86871619387416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356228145) (lf 1004407180440879124) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 9003074061943710777406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 128105521225897) (lf 100066161770526) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162635) (lf 1004403883784994864) (lf 59928820162635) (lf 59928820162635)) (lf 15906726091) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p23089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c40b18e6f1d570acc0b74ea9820e3a9e0b18e9c8fdb212c3f684989c4f0d6c7138e669b9b11b46e64ea582121354242454d8a76115c26b854c9d47058c1b84e278ece0d1c71347c382c638ba3e0c7c30f813a860ae8e9f820e3a76298816e8fbb208c3ee4e9b8d1e385274cc31702913a5e22e85529d2b1c7c29185509d271324748c5c70da13a3e1b383909c8b05747224e8d812a0082745c63d174d388e29d8e229d13041c0a64e878d7e1b92742c3a71a05366e29f8d9a9d0712b425a8d9b86d2366a740c5290909395e3dc87bf109620143b388031cae05d273fce290232201c0ba87718f861dc273ec52108aa153a3d2c8330f4939ee3ff8e7990661d8273bc6bd0d7615fa73ac5251cd139ce08180209ce314c47374e099c1205d2737c6f50e1939b63dc87bf109620143b3880302ea13a42a34e6b90961e8c1654e2389b2388a71cc11b06c238e2723c53502b615143fd884b02320d8c7234e499c921d9a71cc4c70a6a056c72d81748edf1dbc71c83848a4f11b429384849cd311b42424e678242386a732ccdd0702332a731c0610285120623684809cc320144014e5f8212121272ec3070dc9396e19f813e9cb3046470d4087879212da042c085001a021a72bc48f0a8d395613283869ca70a5c19e4e518dde0d1c3814e4f852e0d02726c4e10299392e0a88093009e03f2724c84b0ff5391e3b381749c8b14fc1b5813102f9390e2708e10818304bc0604e4182ca02fc0bd4e3f8a4a05ba70ac4c108d238523d4c80705961f0c3d44e3d9b2e0e0c71dc8031c7320143df46e989ba17843744e378246049c01047258a7613643924e35852e0c1c1704e3381de05ba718c0bf014e0082717c10702dd38b6084816e9c570db40988d9a9c53131c2a34e2790961ee41c140fd820a03f40104e0d8a763832712c53b1c4714942a84e21878e0fca70fcda70e05387642188409c3714e41ab815b02e91c9629287250aa11f8e3f187c990861f223f2c8330fc9386623484bb08fa385e6d58d969c2b11f409f875f8fc6210c3af4e0d89b23832709c1250299369e6d388409c2304a40a6469d852e0b8234ac6950d3a15fa707c8050edd383629187170aa1382e4018805106d38261c18e078ece212c3dc462f8a7618ba0ccc02d03313816268852b09050ec629383b1090516f617d84cd028516ee2de85bb096d380e301863a9c0315e42b68053038537fe41b8763900a1d8a6fec7970ee5209e2ca85ea83630b142d781b08eef209c3bb478989ba12da3c0c5fb04aa022c108477f8b6e07dc6f04557809609340c1877f0366155c2ae81971bee37f23bfc1830efe1e0441d883d0ee61e240cb85591bf91ed640e87b49bfb022c12682109bf71d6440e87789bf31afc26e85e70dcd06c60c181cd04b206c26fbcdd30ee51f163fc87c4833b060c0ce44118822143a10ec223043937be3228dee9beb1bfc30a4df3879200826d9c23b011636ca6c9c5fb1b2537c60c18591032d37be2fa86149bdb1ddc41587b3069136ce0c1820c8f0f134425b4737830616240ce46eb807e36ca371c6e309421baa0b5c16b02d200821a7c7870e6e1ec41a74deb8f0e1cdc3d883488e6b1cd400547398e72002a413c82b0f652036413883d10190ef61cf8417077937a63ab879790761e5a6f3c37d06520d223b2c1430e9f1d3c3b248298d2603ec3a288289bc71e6c415878a8e27378c3cb470b8e1613ec3894de5873e0ef240ac05f096d1d0640a87410f6a0d3a6f1c83b0f61378602c81c2902f06fc0e080150ada087a3a4c749102d1e0e41d877e8e7b1cf43c14ddf8efe20ec3c84ddd8afe00840de857f00421b0c6edc13305c937460f9818b1bb606a42b185651ba1376e006800f038615b410d46018c02086a6ecc0e7051d1e763a0879c9baf058c1a04dd5873e01042d283b88eb70e7c02085a507751d163a2875a9ba720ec3c347998f0220f43cc4dd18386005410d4dcf89a2373629584849b9720ac3bb4dc98b1a00a40ce493d8f0e20ec408462f8a3e133c2a7462d8c5a159431740d190961d9a067c0cf002a034249dc93d127610fc2188958927b24ec4a184351279371e21f85c71b0924ee4a5894f087224ea537c0470b5a06ca511ca230b9629ba6e2c09f0a1d20d634285970d591f3618a83988e9b16e42fe86408e9720c441987bc87bb20d441b874b0e9a1f343b183dd092a05026e1c8230f99370629d84d708b2153a060c0c1180d17ce33885f18be6158c2f84dbf8cee0a2a6dec53b08da133c25b4c8383ae072c6414dbb8a7613643908550980f05740bd4c05980e301425b4db986720a842ba821e9b6f0d146dac6f90dee15fa1fac16500410fbe1fa849f07dd36ce1cf847f0b420ef26d8c4df029d36be0af8161004136b626f81509b571ff46d4c8430fc5369e42187fc9b4b0fdc20342078316063410347df8e9a1f7a6d1c6f50e2136866428c8b03b6323231fc603043d18f631f856d0c79181629c84cd02320bec0bc8143067f1d9c425875c842f1b0c2bf4153842e086c0b186050c0e143a0a4c1530946052219ec33f0a1a0cf26cfc5f90c2918d62d485fb0c6936762cb85e88c5702ac054862a9b37059c0be4d99899a0bd4367454386b6150a6cbc5350976144c2a34d9582ba05f22a1c12102e902662638542812b025404c850e9b27061c1298329041d) (ReplayFast.packedGroup 6 0x151a797c3a708f61014796c7d50fcd3cae0d582049e4f030406c80a1014e3c9a412c47b1b521ff42a247e38a320e9c3f1847a8fbf1f7c4124f29827231f2793cc071e4b04ac0104f238946301a258c4dd0bce12c41f84f09853203b275ac5a107710f761ee86d09d5b3ad423c4e6d89821a3c28d847d1c2a36a424b8eac9caf1364723c5250a9d0f3635a84c108d21a3c28d8d99105a20bc3f68da9079a11e270cc15d1d393826289868f0a8a36ac23e432f865e1eda41ec3a7107937be1e887ec8ebf1d7c09e4ddb8372376a365c3d90d9529be3f78a6f19060e9434484889bb31cd43ab4dc98d1e36626dcce0b05290f6624983d89907171c3694a6f8f961fbc2e383d909261b4220dc3f70835212e14b82dc896312c43734843807e0ee241ec75f08f51d462cc83b48e73009407880650e721d4241dc3c707d520ce0188035090520c602a84b6905704b4010482385e2382240fc5351cd9132e29a8e5687bb132c1ee4153831e054a40ec4df1e1120662638e46902f144c70c4813832236e20ccc5930331203e0c788169017160c6f7421d831e0872404c1d5190520160c48dd88a9307745374537830637220bbc53902ed06be0c281ae852b14d42a4429383120a4a148c18905210a3e0c482948423062414741b3830a06ca0dbc185036d061e0c38210841b061c106420f830e083a1d6c39b07590ebe1cd83ae832f060c0cb441d8a6e107223ec46908f911e6234847882e714e40b941798a7205e2210c5370841106e29b841a883f14dc20f419b8306066a0cac18303291d1e40287468e7720ac39d4739907a1ce23bac83d0ee91fe641e88128fab208c3ea4499906612623f7c83310611f1e42187c68fa3210c3e847b790961fba3d7c84b0f5d0f163db83c48fef1edc40f47f58f6e203a3a9c7f90ea51eb640e87ac8eb320743ac473590761cd23f9c83b1031158640485608fe3202c2b044f58fee13d23f7c7f309e91f1e3fa84f489331fbc24c47478fe212621e2c7c70789002e3a3800a8e7f1cfc005473b8e76002a0dac18503693a5e09081758a7205d22a2c5350a8905f60ae812502f9366635a8d988a8714e42a14e7d8a7639f274ac71b1d2d390e1898e429c0b11b47024df98a763a523c0c1870f010c461888df89bc306346f040c18a7e0302603c53f180d18fe0c7863e876b0e7c1da43bb873e0eea343c4710d0d03b623980ec8353062c0d441c5831a07120e3c18d038d154e29d85528aa314ec2a8454f8a76153a0e1c18d038507060c681c0837f06340df448988da1222241c46d0905121e236848687f30e8c1fc43b7873e0eda1dcc39f077110a629e84288aab14ec2aa421f831e087a10cc18f0431086e0c7821a885714f4215442d8a7a10b2150c1910541060629f818082f714fc0bd417d8a7e05f20bfc53f02fd114626b84508eff06343bf4dd184423742790c0a701423c7e01080fd0246052a6cac53f1b29121626984849e3b0d4478144858a5611b408984849e3718446724f198a7e030405080d5004204ac60344858d4a121204cc4c70a6a050c73d80988ecb131c6cb8765100d3c5e72080209e2b165c356856f0bd53c4e08d82ce9e2314ac0b7811102063c32761c52b08da044c7614f0f9d3a04040878f0d81420082785c53d078e12da720c53f1c8138a603083a507d9114629d852108a2153a401c8470faf20143eb47c98fd2211a1edc3c11b4a0f6c3e487d08fc71f8c1ec47618a6a38a440187ff100a20cc41b87611def133417e80630b9a3bda2a3c5350a8d3c2622d8079029612cc1f94f07899a0bf403185cd028637fc3684f05860a3b22781c539023205d2780c0ef1cd13bfe077814c9dfb123c3b34efb8de61bc42bf4ef98a1a1c423e5c8330f9504ee73d813a9d03148c7404e978a463a5a77bceed02853bd629d85230e3615423cdc82b0f353bce70586d09cbb1afc3508e5c9d2f14ec74b4ef185e63bbe35a86d09cbf135472f447b88d211ea75cc5391d711d9e29c83870f721ef442588330ece20c40ba8eed892e1b42775c5c90b9a29b2774c3a71b053b9e3b3884b105a1b42410c4d310413b961758267070d3b8e0c582b89dc30e9c1ec4edf8f3e1d0e00587f90e8539fe29c8e7e9cbf1aa472f4edd823204fa76dc46901de11f276cc4b302951fa640287e89daf17c468947db90961f6a300c6f50d421c320a2c18f0c0104ee0a2848f02753a0638d854c904311b474043b188da0ec2370c8231041174e35e85d30dc13a0634f8e809dab15c40104e5f88da14a472f4da19a5a07c46d04ed3835a0b3a704c11b059a07740a148418a72382216fc2df1081381e1ab81190706381c70d4ed19c3a1eea765c4cd1d9539ce75a86ce822b04547394ecf8dea393a752c46d0a563a92766c30107293b2e09f8dff0d9d0b7e421882e85bb0b7425a82de9d93042409484d502993b1e27d84fd06813b16234868f08f93b0e35484849c5714fc7154ec1868e0e0a719ce331c293afe26d8e889d7b03bc75dc16302dd3a2609483051d113ae60ba8e07070d3ade29d87271d2d3ad66d4882e80e301c403380209d671c741418398817f14fc0ae817b018202fc06d80fd0295373e2368dce9d63137c0a64eaf88d20e9c23c47a390961e8a756c82f0d9d392e292815d0a7e049426d8d95180e15441c58e4b02dd38b62958e2c9cdf)) (q (ReplayFast.packedGroup 6 0x40ce39e81b2a063198431e502f8b5e06ca32cc53d0cb218f2816d02706e540ae3118730a05309ac5c44df58a7a180c6fa45b38a7a180c2d9864097270c0417246258a7a14ec47688f1172610ec31288f2a04f140427f90269f4712ec7d15027852e0d126fac5b90c812ea615582e0974b013c0654b938a7a14ec47888ed086623aa51cc227045a2f8a2c5c50109ee05ba135c19f044e08cc1168b8f174a2e6c5c88a39172e0e041358ba717222e6c5cb8381204d09ae2fc823d0c8e09ac3c887931ba61fe4107832b17260aac5d4858b1be9409e2fc853d0a7e409c814826b0f22374c0c3808b16b602a406750298a7a190c31e5027847608dc5ad8b8b0b72378251ccb9b174a2e3c28084ff09ee0a8c1588b93068a2ea4388832b0dfe28e2811c53d0a7e408a812c53d0a7e08e41228bf316ea408e04d902180b2034a164c2c918522ffc0f18bb6892f136c2a842c98592302c0f38bb28593077c0f68bbc858f0b2424b82c6a03f0ae423f82b6a03b012c2d68ddf848209b46ef81b2a037136c73e4b0788822c1a584c43508722c22583c43b08862c1a80cc5fd0c51207626985290d3e120201ac3e50b3200d41dd45d980f220740a585d9096637941f64e4989860a52245c48b092a15147248174a02f042429584d5090639a42d080a7015602841dc80791e3e052a80ac097043d404e01a859907ca0ee2808c5c90b8e28f2775c2790c75347615082bc990b04242414c8185060e5a63fc59f0b421c2a542ca8503c6075c0f78c7e950b2a140f481d119092a1668e8c80944728947758a231509403e15f900d81d60a82125c24b041d402e06b80e10851402626284411f8d401e3d98dcb033940161798ef2a0073f143684d1d83ba3472779c4c50b923bcc2a350018a3e133c2a84fff918a110445f4ffd898a151a7fdc5150a893c0628a84410a8900f601e8041090537660128f0302f213b40ac8157008a126407d839d1bb13a463f78e791e0136e626284431b723a427fcc18503120b327e9cfd30ff911ae2e1846a9fef14ac75d4ff5899a04fa780c4cd1b323c0409f4f2b89f613f41a143b189a20ec22ffc5ff07f13c4601b8f7c87eb170479541819b5e3c42095c12b030205fc09783f49fe71bbc3814e31812603323f8c15d018204ac718817e89d7131c2a3446b887a145c2638535013204fc01283d107aa1fb4275846b080a18343f8874501f53c660538f189fe317443fa877c9fdf0574297816e9fdb01a46d74feb894612cc1f84fa19f423a5a795c0611e553f6603d8fd89e63144c7984f0d814e3c32095c12b1b293fa60ae816e884b1094231441f87ee107a7f3c6230e1d3c960978f249fc314847f049b9897e13244dc4fe584e218b27f1c7470da139ce3478e729f7314847dc4fe188aa154a7efc6110dde1c122aac4d708ae1552739ce7308f13f760af83f90a1d3f6e35a8fba9fb3179422d83ee9faf1ad456a4c9f848a091c11f8c9e9fab0d941af8a04965313145944e5b8232396c781403f807e3792594c4bf099a272a4e7c9cf098e2ca27e9c7d108153f4629f83769f9f1ad44924fcd823604fa635cc670dfe31aa7e5c3a708f53f2635a8aca9f8f1b3c7e2ce0b0a893f0e35a8acc9f8313343f78e790da2125c09f4fbf801e086a796c3a71e593ef62258552828b08ac0a245df812e177a7ddc4bf1ecf1a3c28d8f669f73114c2a94fb789ae15427dac35b0242207c1c14f919f22151a702c3b3022238127d9c367052e3b1a7d8c68f0d9d3ebe70e87689d0f003c040430d861a3a1a7d6c06f00413eae2e0825f0cad3ea67b58a669f4f0e8c2874fa59b92382c6cb46e98e461ba27d1c5130a893e867248d968c0314c438c86009f3f1a3c7a34f9d81a23daa7cdc0a500413e66303809f04351a7625184a106ce1a727cbc1671d9d177e2b2821a8baf175c2ef857e878b058c1b38ece80170f140054f95854e0d027c9c59d0bfa15fa7c8ce0b1b313e3e16e82b91f1b374419e4f8b8fe21f141d64f8985fa17243694f878ffe39e43fd87a3023604fc0a180ef00c20aec104828d03560b327c2c315144905962f186e2818b0594062817a9e5b14646d28f2d08f120e602780cc8e8f1d1c41b47718ee220e27c1c8371f0339842a34f7f863605227bec03b09053dee277840a9eab18447aa84049ef300ec1db4f77896a05327bac513097610f41d388249e633cc423e4f738a623be677c8e9c9ee336bc0b74f6f80ee0522720c1251c82030407e45dd8bba15fa7b6c5e508b60a041f7820b007e16962d28de4906b0adc41a82be9ed70d840ad8e969e3f049c78f40bf824a02fa7b4c05304053d9e739847c9ecb1a2423e4f6380760ee27b0c7c90e013d7e0638c069ebb024c0594f5b888e3d127acc4570a4a3d5e26b854e8ebf1d7c23e4f5589de1c027a9c7b50e7d3d4635086e2810f013c040405780ae021a76dc6891db53d3e305840e9e9b125c36746c18d820a6c3434f4b812a02ca7a4c4cf1d8537fe79f8dff1ddd3c260188080825b04b47844f479e7e37fc6cc460f8c1e1c02780c6891e013bbe17a8eee9e8b0f1c2144f4389a23b0a2e9c5d31df61c327a0c3a71e653cfe08d82f502853cf61e0841c9e7700d41db4f3989b21c842aa4f378a4a3702415c13310553cd601d8de50b3e16843884f338a261a3c6cb8dab9b5611e2798cda90ffa) (q (ReplayFast.packedGroup 6 0x2fcc32c8bef0a921d345e240058a7a14fc01f809301a601645c58237171d000e00080d704be40a4135853d0a7e001411a8003007e024c00380d3168a016411b8b42807f14f401f874d011e2d8411b8b5e811f08ec1208bc4807f2fcc11d8b748007000c5d340078a7a14fc14c40038a7a14fc32c800317de2d44003829916e1001e32c853d0aae1d345ec40038b12065c3ba87930a7a000a002c22b0002035c814853d0a76025c04887730ef21df43ba87830f2e1ed43a48793000a00fc0038b5518c602245ba8241048a2f74622808f04de190c326864f18b6314c1f480df08c9023e29f837907020dd41688c2a800f025c59f863f064a180c29e86410b4e18f43218df50112001c5af8bdb048a16345e883391796023c402829116f2157c33f861717be0fec3758be117a6198c2018bd6811f14fc160837506f20d22003c325048208fc5b5833916ca023c0da80070421023e29f82c106ea0de413740898a7a14fc047403f8a7a14fc61c8b4b1bea2f3c120808f16d100265ec903116e1001629e8ba700070cc431e4001a052035c23f80010456000c01f808900120012048c183033206540cb8df1005216242c682748013037c004400581ae40a423f80010456000c01f800501132d4c323826c800b09b429e853b0c86191c324800508ca0fa462b406586fa0dfc612403f812e063c28084f704860924123803f00ca2cec5b98b6916be00bc2c68053032e1de43da8349064a40542bb8021020205ba032c53d0a7e033c81180d51685000e115847f0a7a14fc00182430492091c01f8065019e0364002826e80cb2dcc323826e807f14fc1bc803f16d22d7c5b5838106ea0b445b3403fa0462e2a001c22b08fe000c004c26d000b192c3238c4e8007009c0ca877b0ea608ac23f8003079602c400280d904da0194323804516e5001629e853b0662118a001c0b107c9000681480d708fe097c1358235047a000c3b9877b0f06374c3e28753000200242c9802d007e024422f83d3000a10541f240058a7a14fc5f685fb0f02061c5b78089000a40bc8108bd688bf08f41d683fb07ca09b4032864b000a2fb42fd818687cb14f429d845f0663190c136409180c214f4255853b093a0f2c1f683f1082a19a423180d900ca01145ad403f801200b42c9860b08fe02441e585a9007d024611e83e50c96024420a80ad06610f9611e826c866314f429f8bed169e17ec3c0818716de02245d24091847a14f429d853f0c86192c22f8bed169e17ec3c0818716de0224047c0d5174900fe00483cb075e0eb42348519047a14f4299803f0bf61e04107818701120244047826d0c96102c3e787b706622da45a580d5107100fe5a28bef07d21562004c03f0bf62faa000c0030076105c2cf83b907960f942d48000800706540018196800308f42cf803b082e0ee42c885fb077a1dcc3bc8dd30eb2061c0008009022617e21f2c23d079616a42c885fb004e0f946fb81948b53162432485a91fe2065a1f2c3cb047a009c0ca877b0efa1d4c3fa83e50b1219242d485d0847b14f429f823d048609245e28b610cb7016404980d287cb0f942c8cbef07c215665f6864b04d90f961e58187000a019201fc53d0a7e2fac11e8781030e2db40448005205e40845e940098076105c1de83b908ea00fc11e8008807f2d141f28bee8013061c00480fa800716442c485930ab615642c080230002000c0138029007e08f40c3878b0f36196c6198b81189a0ab460e832b051d196e20b83b90bf21bac62e901316ad17e659e83e5170511fe0c187950f22372c6e98199032a065c0008027005216042ac85890b22163413a822b007e08f40c3403f97d62dec5fa841708fe00fa13ac27518ad06c629d872906321cba06bcb91044640a45c885f90ee6374c0d8853d0a7e196c5f4877f188a1e0406b8b6a8eff14f431e86651891196e81485f90ee6374c29e853f0b9e09dc13c838d019e3a2c5fb878116ed173e29f902d06e90a6606a80ce83ff014c01041b18a0213fc1a881b10686088c5c841b18362088c0ff424b86c22a620ffc1b1205230041158c0f0b1a065c3b987790f061eb404b818f043e18fc2b685750aee304c0ff8bc920462d8c12e8a270496005c0dc82a117f60c9c54c424b86a212b425781c705820c0c1708bff05320dec17f8021005e00dc5a3813916f907fe29e853f0b5e09640d980430096034c5b141b1a05209ac29e81b1180208d45f181ff0ee6374c6c98c130c7a196c60b41ff830612ac25684af093a06640ca8df1180a00a460a84170dd62df20d8d0290a7a14fc12585f90ee61df43c18dd30e921fd45c281b104a6364c3c08a2716d209cc06741b18b1a14ec0d88bef0c8a16a440585cf0dfa1b145fb872d03ef09e439441b18efe289c0ff81f717ca06c45e2477f84b209745e2877f16c12e1661b8d9304622fc22fcc183033206540cb8027005216242c8858d206a08c413acb53170a3194625847f0069092e814853d049617e413a863d0cca2fda818c04b036509d681882510a7a18f413d827511c940d61188c56986f08c461b50318a7a14fc31e827b0cca033c5bb45f98a7a14fc5f98c5b187208c42c4832918c6065c2fc87731ba6083c1288b7501af035c067424ba05240c45f98c3904620ca463185f90b1a065c3b98dd3041e092c1288bdd0efe2dd2818c53d2061) (ReplayFast.packedGroup 6 0x2ffc1588c17182a199c37f8c0e8bfb09a4032800716c516a65e48c0b03ba001c5a342c99722072416485a916e216dc0e081c30602014c5b381eb167516a60e481ed03de2d9c59d830106590b260e480591bc206fc2db8301174607b45cb42518c7216a45a840db84d200040e48251008617ec2fe8635059218943018de10b6e16e433c80db0c7e0df454d8247204918fe5a681ef18811896624837d047e2a6a164c0430bf618d42fe82690dfa000429d872d0592180c00386248593072425684af093a01646f081bf0b6e0c1c1648ba90dcd18e60f781eb1851180e28084ff06862f143018bd08c6b17f402186fd000214ec811809b011211fc12c82290e5a189422f8b430db207ac5e6462583a607540eb8b490dba2d422fec0430bf609a437e80010a7617f439686172046026c5e48089168e07740ec8c0b0dba2ffa30bcc030a0213fc5f183430c070ca4122cad70007000c12245fd84d2305a2fdc2690dfa0004256853b095e14fc1ba83730b9e065c109902301120b8c183872d04b217e623f8bc9168e073c5d9447f88fe072c0ea8b4088ff2d0c0f08bb0808709a403286fd000214ec29f8b6300860dd41b985cf032e08542fc8b670702024423f81ed04b20aec5b886d70e5917e62e7853f06ea09a40328b630dfa000429d830705a21cb45af825903962d72128c0650a7e14f4128404396c62dac1be85f9153608fc0218df516bd17e65b58b6104722a6a134c06504d214fc29e827b04a109a603286fd0a7609a43978bae84d314f429f827704a3033c5ad406584d22e7403282690a7a094412e84190abf09e474544198a7e1064506800306b2155c4ff44198a7a0d7405d8afc84a30194134853f04a2155c106825793e62a441ad8a9a84a309141068a9a848b2a6429f835713e5083613b891280cb09a428084ff04ae0d0c1228251180630045f1824b0652022c1e9820d00ca37aa128c26904ae091428084ff0686094412583d300ca0e4454d43d38dfa14ec18083070e5a0f4a125c53f13e6092c548425184d21bf40008c3104a22f440e981cb03ae309c5dd8c410562311c37f8c491886199c0d8425184d2095c5f48c31048a1bf40008251188a1e043c5878f0f361fdc2af8c470dfe31246218419036208cc1c044198c86199c3358c41187e106431a455f8392157c1c08bbb05660a9c0f181e116fe306c19880e706560b04108455f895a12bc15882ab05c2169a128cc310002072429e84ad095e08f43a685b91886070437f8c4705622ea2122c251048a08ec5f44251980609445f1425784d202d42af80431bea095c5e882451791095e12b8241180516a60f681ef1691169e0e48c03184e074c0f581ed0b230cc45e8455f8152244a1e9c3010aae0f4c54c45578a0213fc72743d395360d1c61d42698dfa000429d853f07a60dd42e78557060e0b44396825904d22f8460b81cb178515765dc8c0103962f3a134c3d30b9e14fc1ba85570dfa14ec183872d04b20dcc14b8325058208941348bc30566308c6338b870a6e37f4402455997c22f0c0e88c5e8aaf0f4c2e7853f06e60dd414b86fd000214ec5cb8557056e0aec12c82210e5a2e4436b81ed1745155e29f837506e60a5c25784ad05c6173c10a800108fe152611183808a6714cc0f881e5177914ce5a881e7168111fe0c786fd0002072427f84ad0a7612740d38259056a1cb436084250dcd119611382b687a72ebc1c58b9700020f4c0f681eb03a607241f28b8a88bf2f6c37f8bde884b16dc04744158a7a197c31e43e5967e09b45d143d3975e0e345c8438185920f941e98bff039a07941c043e5859207245d98bb703a607ac5d8826d16810f4e0e481cb03be07845e6826d16910e060e482c9179209b45a34331838206fc2db805316a10cbe0e48bc3039607845f08b59065b014c0df429983a62f3a13ac1c9182e30bc0f581ed03a62d6462f826d17c109660008229044209645f082690562305c61781c903d607b45ac8053038616dc62f426f8392300461281eb03da2d2c61a826d80a609ae2db81c284d331ac61d42599876305c0e98c6b056230ba11ec23d046a16cc6fa820e847b14f432c874d041f083c11e8bb103c62f6211ec1d703962ef2107cbb3181607445e441b589fe13dc7f341af87162eba032c06518020dec5ff41978a7e0ce41b940d986f62e5a021c0d9007f00fc1238042807f00fc60140d996ea31141228c1281af0cb419740d38e5a2f0a065cb9b172202b61c08b968123140427f84ad095e14fc1a082e306e9023e0e180190afd011e0de82e28087097412c8b6320462f2201fc24904862dac8118bd0800b0d8c50640038a7e0d741aa8a048003035c00080032052009c0ca87730f061dd43c9826b1ba60014030825f007e37d42d98205015223e201fc001174d002627f853b09ee1cbc39886a10e210016030825f030608d4002803f011e011c32c8205008617f432c853d04da190c31c85a7001215245c540438cb2018429e84ab0a7612741368643008602b406c83f3173e2c1c5848a468087189429f853d0126032c02185fd0a7618e42d381b317ae105421240478a7e30e45ee8047035e06cc160855d041e0c941948c4506e20de4134408f8a7a14fc32d853f011e30e45ba8db304d20c94195832906f2308462282d706e1023e29e85fd0b720cc431c403f8a7a)))) (q (q (ReplayFast.packedGroup 6 0x36e021803f0a0213fc15182d10682036a021c0d3060e010a069c4ad095e0b9417181970b9d010e01f84ff095a14ec25784f705460ac417385cf04521c443968bae807f0064000803f03962e2201fc00100322e2c0e4803f038206fc2db805300862ef4032c1ef1681010e0e481e303c20cc201fc25f0702072418082d10aae00145dd81e303c206da00cc043003201942e7803f04462ffa01fc04300ca173c1138193008601942e7803f095e12b400c819705c637d40c7853f06e6085410983250582001c0008381056e0ae45da8bc1044a2efc06981e70ae216dc0de8533177a00c44058021102203943cb821083cf07240e1808f00a6165c29940d38a761a6434b80d28327006402180650b9e00040c98548833b37f40ce4065807e00640218001039212b4257855700ca0b940028c271776079c0f281b7988209b45a6403f8032010c000850109fe14fc1ba803f00ca06dc00281f184460d0a0dbc1c9184e2eec0e681e703ca1642032c03f0086140427f82210686036a01fc019008600046008381044e185a00cc0430002140427f853f0032300403283751806185c0028341054608f4609803f04ad01960218019000e000427f853b09ee0c1c03287310e5a190c3118711181e0ac4159823d17662df4609858d0a6e17d43be87490c2901960218c170033001c000853d09fe14fc27b80190c7a1974330866504f61c3c03283750b9e0b44110855880cb01942ab80db800a2e72032c53f0a7a033c0e4850109fe06d45ce800500ca0d045b88b5f054607445ae406588322a9a00cc53d0a7e019413d80cf00322dd406d8c450832244a06dc01900ca036c3398c5b000214fc1ba85cf05a208845ee81d11781036e6348019975e14fc29e806504f6033c32180070002072427f84ab095a14ec27b866d0ce6036c0c78221036e0dd41b9830705a20c1410a872d0b7e1c4435386990afe0064009807f17162e240e78b3e836f13dc280853f0a7a033c27f8b9d000a0d041538711154e09745ad40db8a0213fc2e78343000a310c5f48c4116d6160c6cf893d0f01019600081c90a0213fc29d8065175e0024398822f044a0c1c36e8343000a30c45dd8c4103a207a4301832d1699019611185ce800b14fc0018245000a2a6a021c53d01b6157c06d804300ca001c000853d0a0213fc609863d047a0a8c5fd8c1707161c746018341064e2bda0dac5b90381036e0218b910a7a14fc13b8389019e2d6c489825d17390196600838f1875010e5cd804306f2001c00081c900ca036c5b1838117fe06d4609820d181607c45a38053037e06dc5f18229181e1d04405420d81b606d460980010702010c5b1806506f2001c0e485b7038228e40dbc7810f1a1ed41a583290656300c16b8bfa836b036c5ff804316c601940038001039214f429f863d1bea16e45f181c10386409c0298b4703e2302c20a81b507260b5c5fd832b15ce2a5c05d8a0281b70194021853d04f218f406d81b7045a2f020dbc04316b609dc111891304aa2e3a06dc001000e088c29e82790c7a0de40c980db036e093412c81e7041a2fba12ccbe5069e1e02126c0010a7a09e431e81b7039216dc0e18053049a07941068be4849b2d14106c255041906de0e48c2b03ce079462d81b184da2d5206dc1c916ce2d740f381e516e209b459d406580860194000853d04f218f410680db03622dd45ee824d17e506c60d8825b049e2d820d8cb5f04aa2f1206dc22101b606c45af825d17a20e345f041b184b62d9c0e68b5c81b72f7461581cd17810196021800116c62ffc5e481db1816019412d824d182616cc5f1406597fe00045e481db181601946098415073101960218b631792012c5ff800107020de400385af00ca1e041138be280cb1e2c3c6873d0f6a06dc1a582c1058a0c947e88c02808714f429f80cf04ee2e42003c26917220004032826900860b2400380899716074c5cb40078112010c06d80070dfa00040d8830104b20cba044c00100ca09a406d8043059214f4003863d0a0213fc13a829901122d7c64f81d30396092c5b38b5d05460d0214cc2750dfa169c0d88c4881130004032826901b6010c164853d000e18f432080430002019413482c904ea140427f84f704960d041a1809b011211fc1548eba84eb12b42578b92808714f406d80070c7a1bf429d872f008618d42fd8c6918922fdc129837d1535036e134806500022da4600826f0aba17ec618827501b60f4a137cc0104de0a64612455d84d230040328b6900020724180827504b215742d4c059037d09d6000850109fe30c406d824b06820d0c10982a32046022423f40db847e08e45e7902317cd001e13480650002140427f80db059216a40038b5f03a6072c5b38b5d06020a8c12c8b6b068208fc12540078b520004032826901b60b2428084ff04ea083c003825106020a8c12c83410c7e092c11f8b4303de2f6212cc2a30602140427f853f07160ddc12c834488bf13fc256853f0d821a1c14f837684eb001c2d4800100ca09a406d82c90bfa09d433386390c4a117c37f81d516a518e6000847f04d212b425782ab05c6089c31c4641847e091c5ee46398a0213fc1a28fd1072109d6000826904e9189661681d317bd17f6000806504d2036c16485a908fe0abc2c545a98002019413480db05922d8c5e485a90bfa2d1c0e781d91766) (q (ReplayFast.packedGroup 6 0x1b4a0d8c4bf0361180e18d8f6e8bfb02cc0cf85fb857e0adc34282a08bf3099c51245ef824e01b40a545df820e037c0a445dd80fa3dfa2ecc1091b99173e7a78f7280cb019474e45bf8a56058c2d9c11302dd16be2248f448b4f135c222854e8b2314741d38e728b1714942c5458f8a4a1a2434789610b17133c0898e688abf157c4994583889a153c24f84a30852142c0bd412f8a323f2a074c12f01d200820a0c11b0d6a13343f78e790f4a117c0a082cf0b8201840d5819f0409157e1a989248abb17242e389828ab30d4c4ff455783ae40722a4c6b5200914de2668f468a67130c7a044f7899a3e22256c4cd1bfd125e25e87e28923130c6414221862a0882240cb29139d11fe25d8f3288bf13347774425899a3cfa20cc4cd13711056180869c83330db47cb4183830606621f2c0d11e050f4e25d85131049079e0928d9a8327133c0c941a389b637e20d0c297034606840f343bd88da1e1a1c0c0d10a721bbc70d815b09221eda1a7c2bf056e1a14356434b82ce05ea198c39f0a560cbe089848285cf0d1c7ef42d19cca0dec1be8cc685931c7c80042c58e321a8438542a9815221e2151c28305371c8c1cc42998b92363211cc5710ad217bc11c85ea850f14747bd8700850b0c5c1c8427b820e390a13ace1d0e0108fe295823e84df133c28f848084db35a46a681d31a6909a61cf823e84bb1bec28741b18d1e06c212dc53102261aa477c42599b0a35343238d8684af1c34286816e84a31454804423988b608e20e7ca85039e202468f81e1191109361cf83a109be0fc2125c27f0731091e80a8234848b1bd438742438a620e8c23781630dea143a11fc4d5190908f628a843307ee3f4c7d14239873e0e8403c84df07d908de26f85d88453188c38541cf950a323469081cf1a5908960a283448443067c138820a843b08bc38541fd812e08720f9c2fb1fe9079e16e81b9037605ac6da834083a3067c15c41b18a363d8423e41af888e20ea0c9c51f0905036634f8e7081a717542ee40cb8a4a125a048c8ff017623ea044c4c51c11010e27384f31cfd00660d78018807f00ec2cf83bc806b24cc1b089248013000c0008a688007000429f8379000600d40e88009007e010c1ba85cf052e034c0dc809704360adc2bb8065806e0404010404381b22e6a01fc009006a2ebc065837903f6010c0328193007d010e0048035019607cc001837905560242004c035175e032c1bc8001008601940f38379006a032c5d780010442010c00481b10111079e01c81e683a3140427f81cb8322063c1a24145812e05120d3c67f105100d6001803506060de428084ff0a7e13dc1ba8341054a05ba01ac03506f200040d381b181ba0a120d3c1a7006a0de40008287039628940d8867317c22f0c0e78b58836306c45d88bbd03ba2d020d8c1b1168607445a841b1839e07a45ec41a780060de4000850109fe14fc5d781a706ea07040df856d002a086c1a141a780060de4280853b05a20c1c767872c806b069c001837903620a942c54019806a00620d8c50109fe14fc0d883408397000c000850109fe00e415181a90bbe0d120d3c001034e00bc01c85f91449069e0008221039607f4110830700060de428084ff0a7e1b7410782a3034d08860008a24841b207c1c341fd80022894001837909fe14ec27b820d0e621cb40fe820f0cce1c441598ea683fb0a8c15782b103f908360008a2503972f8460b81cb03aa075c5e18b5901b6317a001c3790a7e0dcc00141fd800213fc27b8711057a18740d440098ce600220c9c4ad0a76127433687090325079e2d181a88007000c5ce40d981b22e720e1c039035106de1ab89b483630b441ba41af8b6e07020d3c3750681065e0ad8f0281b7166c06d41938dce1cc206dc1fd006606a2056c29706e902262998bb7169207a4614406589fe13dc388803e808719b4143403f895a14ec24e872d0e5e19cc3734035806a2d440f08bbc806b078c032401997662d1c0f48c0a800f1c348158710800b0d5c49940018002072428084ff003200fc0028007006a0a8c04481c1037e010c2db80530c7e3f44047c2270689022601f80350546001c0028019000214fc056850109fe0d040448bd103ae090c11b8c41188a16cc5f440898a7e08fc7ea8bcf17960c9c55a4035800e001400c825f0002072401a85a7048e08fc11c8043179a2f745e281ed0b662f62021c247036a409201ac0010032097c00380050a7e0dd401a8043059100d600080890031001e0028001000e006401f8035011e022201ac08f0a0213fc27b849d05460ac41578e6901b60d041258bd1188e2dfc60d81d503ae19fc0738b4d188200d461e802b08ee163c41440db8a7e02b2047c1c90a7e07040df85b700a60944151808f015b06bc1ba408f8a0213fc1a0824b0c7d010e0e482490476010c6fa85b917ca070c0f580531689010e0e48c2b008607ac0d84005800200640028301011e07245cb81ed03d60f92047c0010032001418080888087316c0f68c2a800b000400c800504be036c056826e800b036c02182c1007e069c0d2818b0032097c0038001039214fc137800506e6173c0cb8325042608541a587b30f36064c0de808f08be1a6458241938392070c2b885b7004203941088c1903da307a002c1c9095a12bc2ab82e1000a0a6c61381ed03d631045a68e010849) (ReplayFast.packedGroup 6 0x37641b2890c90ab0c547c340818102082a3bfc363032d1196232886b11c61196172877f0a56119414180a902de055442a89930a2a1e1c3fd80d11e060d441c88301062a28b43b08abc90ab14ac0b7815501520a0c262845b132605ce08c87870ff61ffc0688e791e0605cc1a880b50722038c1748e6281033da40404465924a232c28a84c50a8e1fec06883fb08ca20ee41d89329073057c096477f8efe1e3e43588e28eff1dfc3c7883910a702a4540483987f6246c2328855087a2c3240cc3011d1d08a634482288f1f1dfc28a878f06020c5455e89ab0ec228b23c7c77f1032214c14183911d660d4426285150a8e20e43c787fb02322bdc068815b02e9214e3bf881910511e3e299878f15b92066262851510320c0475388529033131428a881905063acc7478853957a2b5434787ac90330fec23289248eff1dfc1808853050602a474783911d660d4440c886910d702a44f74869950210cc26285150a8e20e43fd811901a205d40bc819702aa02d4574816f09f216ba40cc9ef0a2a206426285150a8a1fec0688839032e299a42ac5151031214e1fd84651052238a40cc9d115de206455048299196214c499446586020d9c232882890a7145426285470ff6034441dc19706c6244a414c30106ce20a241cc9b50f1e2782232c29708ca0cf2414c297067a0adc04b80390165209638e8ea710170ddc1cb480985061c7474e839702aa3c723bfc9250152297a1c9c71d1ce10b961c982e51602041c1fd86c51c321ca40928c07062e1edc709839901aa013c017809309be020c13880b28c7300e40cf80b285cb0e4c580863916661dfc17288088eff0b940ae816f0a562cb2172ce4502ba0b940778f7513762aec44b889905ea1ad47dd89430efe2c42172c47508d2131428a85351c8a0fec70c82e50d6a202c21e87ad074e151434787fb0ffe276445588a90fde0bd408d86d10fda25b47bc83d11e4e3c64649480b9c8a38641728b111f4a26ea172c475098a1454172868f159d18e631c8b328fef044c2958fe88c731fdc31c880982262cb231cc7f70c721a246e78b2c8fef18e4347815d167225bc06088ad11623c3a074c15d1b2a05fc04980e88eff03047874639898a14542a387ff0fde39145688d9913b50e4e580877f0c720e4a3f1c4df1d111ede0838e988f6b0f1c1f942e595921eb455d41f5805e0e4417280dd03ea014c0414639820e0c5c0a486fd0d8a1ca41cc80dd12dd11ae083846a880338746d4851d097e1a3c23c84010c711eb621e83a71b561512235c4d50bb238b42f78dae872728741c98b32885710ac21683c708cd0e4e235877f098a14742a387fd1b520e4c07781131d8a2cb21c9c39313b51e3e28e84c50a8e11a423f868f0d190e4e18086fd0d8a0e4c394839919d632b406e8f288727147426285470ff6034437e86c50e520e4c3c7892c87270c041b3829707260b747c682b68d1b1ff470e87fb0a7214740ad86ef0f6e1006200870088d71dfc3d6851d098a151c3ff8e790fde1ff43e887fb01a21ed435a81211ed61f8c23a852b0b7e26cc446888b1b32117c17a8e910d161a34268846b15b51f8e3da89db1f4a2cb23dac0a914b91eb628e84c50a8e1ffc73c87fb01a214e4462891f10aa04647d284250d6a0bd476e8dd906ca243a3cec053038d1dfe3bf8b388f1b3754244477f8efe1e323cdc5ef1e4108e626f80790bde08e40a5479582c2057c083806700e21e4e325878b83160ada3bfc78b06163b2409483fb020e3a7c744865d0292057c0b084df0b323de42ef879311462c9c58780710efe3a122efc5df08cd1e4e5898b2d087a3a123c5c78b10d621a40838e9f062e05240af816100e223723c5c78b1142228c0838e9f062e05240af816100e2258a3c5c515098a151c3fd80d10a621f0c3c547919b5e3c3a3c6ca1d13b61e4408c85310f1a2ccc568878705ea1ffc73c8ebd1fe91e461e289db16661e1c3fd80d115ea1e3e0cb836315491e3659987870ff603443c5caf51ed62b423c3c51509d50c26184827d1d1d1e0e76e87819cf613aa3bfc43d12c51df60578f708ea726f44db89970c2202ec329474d8d1e18723a4c5c70b9223a23a0c35b06ae2ad22acc55914091cf61a38e068e131a24347858b1349194e318841f0fbe194a20fc631083d111626b84451c411b660ad83571dfa1b4a0a0c19f02361ad43f787a50282366416580ef0d120a3415e46d382b60d5c75c44e789ce3dea366c3570232065c19f85bc865f1494267832e8d4f337466d832919851a7616f87008d0b063c04b80208cdb357c69e832b1aad19a635a8ab68bbb041c2ee4333981a31543248c60864f0c9c6a08d5b065635ca193c3331a7e0c9c69d433386660ca46ac4665803611cc7ee4617897e185a14ec4a31e3d03b614e812301d9198624d84a9029919762508f76847308e426f8079014e3c842b585731bca17ac7f5465b874e17346c1459983220634171424d893e3b6211cc079047209322acc3570ab10fce1f983ed0b3237922ecc107047e14ac26a85d90b423df41dc465982c2057c083831b029200bc2fe464f90a6240c0578dae8c97057c0c882a10af636ba320c4df047e04241f1814a8c7f110421a89568c7311a428c87c68c6b107c3ef86548c4b043430145618f3a1582246c6cd091a1b4a30ec519097e171c1d386179d5a))) (q (ReplayFast.packedGroup 6 0x223441486fd0c5a00fc115823300512236347895e805333c467f8cbb195634246678cc50052164c8038de690d73cac75d486982e60fec37e80a90c5a06ec1bc8171001618444148d150d1e29f2414c6fd09eb1b1419f84f51a2d2066017822305b91f4e21f89408077168401d8de4867f0ffc44641bb867e06ec2678e75032616841d286890c5e10bc7fb852b02e614741fd816f1e223d8c0b083e307c202cc110896f0c22103c40187d30dde1fbc4da84f7147518261c8822d044618f415b8609032237741504217899e39d434d81930b4214ec236863d05b20adc0c582271056182410b8dbc9007147420788030e011e3e3778af485b7168431683ff0c5215e40b7877d0b3e08cc7b1815f07220adc1e482a105b30b6c16c84b683770de40b8800b0c2206ec1fd81730d3a345c37e852b08fa18a42b690190d8a0c54413859f0f1d1e3629582b10f191e3e68c8cd10c92344a384cf6309111a761fd81bb06f205c4005861102e61bf41cc8d170b3f08c4316459d893a143a27ac6fd0d8a1ca223ec59d0b3e12221ffc5670aea18a219fc3fb014e0cfc2c5832f1e6e1aac1dc433f82e60fec37e80a90c5a0de40b8800b0c22345c0ddc6c50dfa1ca40b9c37902e2190c02485250e4e3adc0b9833f11961c9c80083150a4a05bc0aa8f59037609e41cb835107ca20b46cc845f0d1e0f142e68b0c878b1a3c526433f86f205c432180490e4e3d642928553200205cc1808419085e3ef419f8709134a267c79689a2867f0de40b8864300921c9c2928ebb02de3adc800815502e60cfc13c839706a20c0408c853902ea24543b486ef08022b2a19fc37902e2190c02481bb8a4a3adc4824173873209e413f899319d60bf45124089862e1edc32e8823055202841bb8129107201ee2cc807080931e3c005c00b01de0b940448173032e01ec02488cb01de065c40c89e080930b94005808902e601ec0dd80ef032e01220ddc0ef032e0b0443589e080f703bc0cb88cb022603bc0cb86b501de0fec4e88f751f7626fc17482f3131201ec7b6419782421e1c17a8e7b1fe905ce044800b05ca05cc0cb89d50376206446141bb91861c741608868832f0b94005808902e6048435a80ef05ea065c44b8b36832f022400580ef05ea04845798f6b067e3fd20b9c9d70d6a03bc17a8fbb02262caa044c00b05ca05cc0cb89ab05ca002c0b98197037602221c9c69d0d9d06ee0dd82e485bb025c05941bb86020d9c41188ca8113065c044830113c23acc4654089832e03bc08984c50a2a14e44da89d102b61bbc23480891d8a06c41ff87e509e9065e262851501de1e1c3fe8da9032e06ec16e811315aa2b2c7b2839285bb131407787870ffe39e476e82fd05d21ff46d4851506ce044c1e28297067a063c52a8b31116a068423e8689057106ee0cb84c501de1e1c3fe8da90a2a3b140dd8113159506ee3c387fd1b52131428a80ef1d8a058c08c87ff1cf204f40308edd05fa0ba41b38113052e0d041b38297067a063c16e889f149a068413f81bb0572082c2cb8db4832f1e1c3fd80d1098a03bc3ff8e791dba0bf408982e90ffa36a428a88991eea11ec1d2882907220d440cb8a3b15ba3f644994829850620a244ccaef032e0d8c550417382e6275a40cc71d1cde3aca0b9c00b05ca05cc4b4828310322b3244bcecb0d120e4a0b9c17312d22b3459b83011d6505ce089846502e51e366e7878c911b1674356486b8e3a21a61bb8c8090ab0bd435a87ef0f4a36641658689051a0aea412c367052e3b1c75d482385060e42404c14307ae3382114c22908f1095e23289688017002c12b846581522a0a12bc00b12d105ce29c892b02b61bbc59584010ed2065c1b18aa280171194172800b02e6095c40480a912ed202645b82578582131440482831046095c7fd843d104a283a12bc257104713141fd88231ff610f4508482385821ffc3f78d991b921a2450c852b1fee12240b78dd51ec6057c15e85670541202626288091ff610f446a48098ffe1fbc6cc868908be170417a86b5098a215446a85cd119905ce0b9839d02e6232a203c52b091105ce09086b5098a14d43c382f50ff61ffc06887ef1cf23dac22f8d9902861704344885502e6202420388231fee2b747838a3a90472c347838a4c82e71e1c3ff87ef1b32117c3fd80d11ed624cc34482f5024213143ff8e7902861ad429a839302e6101e234868f09320f4458a4173898a1ad417a85c110aa04843ff8e7902863b743fd87a31ff2034429a83fb1bb221a41b2852b0912375415e828d1046289a005c46505ca002c4bf886b02e5095e3ff87ef1b321a2412b8a2082e7046c17a84c50a2a05cc203845f1b3217043448dcf11c21c74385860b007e151c3fe87ff0fa239e42128ff500c20fbc2178447081e102c23b83f71429101e28a8f8282e7131428a8f910d121a3c6e788d88017002c0b942578e3a14c412b400b80160e76054899282e7002c4654049898a14542a387fb01a23dac45e400b82420f2c35a84c50a2a14d43c382f50ff61ff43ff87a30fa21fbc73c8ff908be36642128edd0b821a2403080251b9e2234141845b02e60fbc27684f102ae05641d284070fda10cc1ce85ab0092002a446c6890ff603447b588690d1e24cc1c9897490ab09fc42a4869898a0bd43ff8e791dba109435a81210ff61e8c7fc80d10a6a) (q (ReplayFast.packedGroup 6 0x20bc206840b074e10bc7ab8090830734946b08d6706921ddc0c142198c860fec37e862d01460ffc3628101021e067c15c8191201a0b5c10082030b2a18a42b685771f5a17a20fec4bf1d890716011864301de1bf41fd86c5067e089c080810f055a0ad40e286c50dfa0fec321833f0c220864138827d05ba07f419e42198a4a1b1437e8163044e0fec321833f062a0e447478219014608d40c7833b078a080c1108ed5038d0f16113853b0b2e1ab42b784711b3a143c2d383f88433058c30883fb04320b741a283af8dda06c44b0421982c6184479b80a10432086c1a286ed03620ca64e882f51595071630881c503fa091c194832b9e6e2412194c61108320c9c0d88a80864f184428e84ef0dde2bbc56e843f1e5d0866540861d14e1071618a839104e208641938a66837706ec00580230c861bf436287291a3506ee0dd80690016008c30886430dfa0fec362833f1e2a190c37e86c50e52363c2e48a4e8377002c01186110c860fec0dd81c50d8a1bf43218728838b0c5437e83991fca36420ddc0690016008c30886430dfa0fec27a40db9aca348c7dd804881232af46cc89be80d3044c0054049805a164c1d787c50ef6066a01cc56d0c51008e01c811300460ba4077830100d1008e0898039062a0ba4011837902e2012429280ef0e4e3d6475b8553083210bc68d868f060223047e4893f11de173403183dc8073044c1bc8171009200e417f802307d6036c1bc8171009200e417f80230122071206dc11306f205c4024803905fe0ca41bc8171009200e417f8113004603bc080810f19d20cac1bc817100920bfc06d860b01461b145288271033e0e440dd8235057215942b685790aee204c16b80210402080c03785e885ff1c9c067c279073100e601c8a8681230d9c74782971f1d00e6011837902e2012429287271d6e3ef42a983990cde19d401c80910d9235dc37f8d8e812305c406780911949008e01181e5950e02a44b741c593b60bd456841c38942128c17041bb843e08d20b9c0e10aa6086c1c6833c80d301a47dd8b2c81b71e3c0d88b2c80471b1437e81130566043c11383fb0dd60de40b880490a4a1c9c7ac8eb71f7a154c2a88399093609e413f86750046105401c80db02db27444c4865b137d036e17a82fd145900e60b880cf0122328a011c3fb0dfa008c34186fa8047149429d816d012a143c059844d07f1002e0dd800b0046070c1fd86fd02e6149475d816f02be036c180851d0c2200e40e280a90b1e36441c580351afd07161ff82331a3900e637e862d06020c54174852502de05840af8ebb0d8a0bfc059800d007200bc15e82a10ace15bc2f581c51a2e07941c781cf07890bfe180831505d2149475d86c51e6e17c40f282998d1e2a020f2c29905fd077e027807e81b7184415f803907f61bf40b981e5057614940b7850701b602a4116819f0722345434788c10a7633940ef82fd010a01fc02a854b09ae0b6206dc2bf0c22127c3478ce50d9227440ef80db1a21127e3088d148387002c2928ebb0376127c174816f02aa0c040b983290385127e01181bb02e60afc543819f14a20cac1f5c32919d10cae17e89da86531a3c59641e5846618b2011c00b0a4a3aec0dd81730a3a1bf41fd86c50d120cfc0b7815500460ba418a83011e2a079430885251d760bfc2e48d1085ff094c31c8393097e13344c242538d6a28b2113c5650aea1ab20f2c2e90387070c29c878f00d21b3c41784011659070e25f84cd139901a635a8ad08047002c29286c503761bf40b7816102be0fec01d8173067e1a2475d806900463c540e1834f044e158c2b285690ad6160430882ff03ca07f61c68d1683cb149475d81fd0c2205bc0b0837907f60cac0f28eeb0efa0fac4c485c91aea35f46a18d8b0652094c4ca43eb8c2214740ef82fd010a015426b85a707d610bc24f87010c731bbc51d449f908e1f5c20583f714910796059802f03be26242e48d2903ca3262195cd63195e357c6b28d6d1a7a348c01585c9065237b40cd42ff84be14940b7850b1e6e038406e854f1b8e127c672900b03be26dc21a87528387168c11681c2844f01a40b98227071a276c528825985fa33aa113c6c50dfa149475d8069069e15940fe856302e629445438eeb13b60bf46618ce70d4e33741298a9480471bf41bc83fb0d8a072413e82710166008c01c802f069e0adc2b3858105420b04543861119ca077c17f87ab0eea066c65c41df995204e463d40698a4a1b1437e816f02c2142c28383fb02e60cfc75d837902e20e641c8879d0c2201a478a81df03160aac2d1803903521ab405482270ade15d42bd867d0d0236bc31c82590c92172417e82f31aba35d46a1832b133919264c4854b85ea28b212cc53b105618ec1718de100be12dc21684d70a9624ec6c482590c92353a31cccaf1abe355c33680e7051e1c4c1a441df8dfa1b141a785630aca405431d869d0c72172469481df1aa118e611a8a2480d305840af88290c7200e479b80688f3b05cc3ce896e8c7318e4414c34f106a0adc101856705ae0a823cec173041302a454340698f3a062c2d186ad0ade15ec6ce8daf00d208240dc83768f3b0d3c41a820b0ad215ac7f642219ed2088234ecd491ada19246b8402984061e74105400b86f205c40058611037605cc1fd869d105221a44468d1b111a20a468a838b071e) (ReplayFast.packedGroup 6 0x14c414c80a91e1e09fc0a981b9094e0b8a13fc0a1014e20aa056c345015a0d0a13ec6ab1b9909b61ad875d1cf203443d187bd02f20b3c120838684bb0d741ad8a8e84b3171c21f8654843710d405d841e83eb1a246e7415f8fba1f9a06ec35b156100fe17d873c80170fec362800b007e068c29284db0a9e3afc08383170f6e1f0c0a68e3f01be00bc093808f0106192c1f182bb056e08fc0c585a31b5e15ec35640398ac600e2064c57b0aee0e8c12e40918ad615cc2f4407d8ad215c42f4403f80160de41fd803f0a62041c18b87b71d3e1f0c0648661005e1404286871d05ca01f4048808f02da229c7a580dd09be17bc3c9877c81bb0fec083831701921c743db802f1cbe1b147bc85df202217c40af80dd071a1f4c041805304d905b63db802f062e0aa43ca40dd872235ec06e87d282bf28f4525843f074e3602047c1070c06196203ec3fb020e0c5c064871d1d3e057c3db865d0d8a04a4744859909be023c2ef87d303ea0e3403e90110be23432064c3990a6205240b78661005e0374280850d1e9608c438740898ad615cc2f5407d82923dbc03e806b0c9e15ac2b9818d031617a4101403f801600fc3db8317073203744b440698126032201fc00b062e1b14394800b020e1edc03483fb0112058c076816d071a00fc15d819112d2023e15480a100e100fe1fd810702da1f0c27d81630d8a086c01f82ab011d00fe1a782b70c3e00fa10dc6c5044e041c3e184fb02c603b43db896902c600bc15480670142008410d8191068905b6411816c8113002c0838171011225a2064c04f019105b61c88149103221aa034c00b02123fdc295826909aa08fc1fd806907f6176400540699c0a17bc71683171e0a11ac325818b203d002e005806904ae096413f828311960fec38f8df909ae0b7432186c504fa17c40b6427d862a09f416b42db862a09c41cc4283801601a4141825684ff096413f82831bf21c7c26b82db062a021436286430be223e4194894885b7190c6fc84d70e3e1b1416b83390be20b6a19cc27112090cc62e48d12850709fc4ba40418082169213fc2590c861b1479b827f04fa17c4141871f05b7344c2e385c9147d0a0e13b8a8a84ff3cdc12c864307f61b1413f871f05ae3de418a85f105b60a0c193c0a914e10b6e36286430be22c342e38d53149a098c55042838b8e3ba213fc0a9151509661fd86c504b20b6c14188c91bf21c7c26b82dd04fe27344dd832704e2264213fc3fb0e3e37e426b82dd0a4a154c13f867502d90a0e1fd86c505063cdc13e89cd13b226ec4c385f10e3e0b7432d42db84b20b6c6fc871f09ae0ce41d7808507f60b7419843af8a4a1c7c070855286730fec16e827f04e229b468583a714fd0b6e12c833905b625b429287271eb2154c042867511ee0ca44a3433984b209fc13e896c84b3096419c88ca87270e9c4d743398a4a0fec3628eb71e6e27344ec89bb0e3e0b5c16e8315064f261c2f8865a84b30fec12c8315064e0ce46fc871f09ae021416e8315066323e44b0833112910ce6193897486630e9c0318c96865317340318c9a864f096418a852507f63adc79b82db0e3e0b7436285f114a22c4c32d8b2c85bb31fc1da42db8a4a3adc59c425985ae0b6c59c8a550e4e096216dc2d716721c9c3e642d78e3e0e6214cc01502c23c3a119c6890b9d08860af82a08433067c15f4173a01e0ae2034c1730d12162c03440818a5612246e7847d1ec501be040806f0415085e0898dce82e7002c03485bf02e5060e0df81c100ba16ea0b9c1130a56133c0c18df902e60ba40b78155060223247eb84cd0d9e20b401a83e4838b044c0ddc4cf1cea3ad40c9418387f6060c0dd811320020e3439384cf1bf20cc429d852b08da39d40c9816f0b420b6c7888f630a1614340af81610b4e3d2c34d8608837703843174183822605cc0c183fb099e37e48008727167214ac54580a3072205bc1a888c902be0554267852b1e2217f41f2882d09ee366451541b187c620cc1dc418382e6044c8008727099e37e4198862f0a7614ac23683fb1cea064c2d082db072205bc7888f630a1614340b08f4b0b4e0f7c10b417382263cdc26783fb1cea064c2d08f6280d3044c03440db87920ef204bc40909ca103a034c00b00d2096c59b409195e60d845664069801614ac1fd847d166e1aa47a18708805b3664011c7711ed5002e0058069005a008a01fc339046900b62c780a90531008e034800b0d1e2caa005c00b004618441fd80690376025c016803f1a2a058c32180ef0dfa18b411580a9075e0a941a2403f805a0ba4011861101de147401f8f3708320c9c18081b11f920e4a01fc2e912c206c473686ef136900b604b80230c2234541fd80230c86184404b81830a4a03bc37e83790c5a036c192803f0b3e08cc74780911ac2359c6928349005a164c80340db8c2233a406d81b10dde18e417e89b481b7293417e89d0812f060c29280230c22190c07786fd07f61b14375833f1e2a089c08782ad056a0acc0e2809706ce02446b685c70b92094c06d409787220cf4111809702e602ca0e2c61101de341c65c8d110b8e172402486390361060e0118611038a060c68a40918a3a02420c1c3fb0a3a008c3218611062a07140e4852501de1bf41bc862d04e20e4410c83251d1e00fc119818301230ca425f8ec503621f9c6d484ef0faa))))) (q (q (q (ReplayFast.packedGroup 6 0x38ec272457788b218ba2b9c6b502420b2c3d38e611c1e15ca2bac339105a20dc0688e610ae7150c274854689cb145c2a3448f8a2e10862628fc687bb19543ef842084fb123c7a641879bc6061a13ac6b505de0d6c09082cf0da20e1c2ab817884af1504059423f887e13920b0c3571d81023e26282ef1f69002e1ee808f1cbe0f7412b808f07f602cc00585d909b604241fd823f0a4a153c73a85a10362052c09381490d120e941cf842f1eb238143e18eab1b5e221c44988950dde184440140b387ba095c26d85250a9e0fec0838ebf0f86023c11f8f491cea17641348e050c8209f41f186891b823d642d385ef022e048c0a4868505d21e34755815502c236bc05985790c5208d412f827506b63ae213ac88110f621f413a887e811f023c429808f12c10f1630883c48adb038466643c5878a0b9a253c2e91081023e005856704ae0f7475f85250f86129c06584db0a9e15b41fd84750d8a1cac7bc81071d3a023c2f9817106e22adc57c8b0115ae0d841d385c71af115b622e8938894f002c2b384a704ad159e2b6825707ba3afc00581710a4a1f0c1b8810708ea0fec3a085730ace0ba417c82ef02922af45168073074e0edc67a45738a4a041c26d854f01961b1422e80a90c061cac2f98e9d02c2029c06f80e1029615cc2fc8a231a9515ce45688b10539159e12b83dd1d7e14943e187410ada002c0b88371020e11d426d854f01960fec36285670e563a747bc86590be625bc4a48749074e35e22b3c4bf0e36249435a856712e915b612b83dd0a4a041c26d85ef1b82216442e877d1209140e1d385028acf16444a444e58a320e9c2e384e48a970c6c10c45378a4a1f0a285ca2f0b922b6a281c4bf0a3211e2272c4c909c9140611f839f202d11260838f6e878f0f1c22483f2847308e422d83f284bb097427dc3711a0113d628e8e5089df1a2424643dd80160f7412b44ed887e3b82272c4790fce36a46e1882f0d9502b605480ac893f17242464457868e0d5c7288ed10705111630383f884eb10d430883f70a3a09d472843dd81b6232c06d839c878b0fdc21f8275908e1f5c2054229879a3e7a10dc4cf1ce9082623b8cf481b70f14104844501b608a437a852504361a24388849f02c605c41ba81450685086e79b891305f604641ae8265070e1ee43de87db0fde39e410d848d0b7a0f744ae4229888a08a406dc445078a036c79b82fb023225d428e86110b1e09d448940db888a0f1406d8208882b067c19143c995aa1a3c56543a1874237ca1dfc297082904b6477868f11ed036e26b8f3705f6058c08c853b0a720fec4ba885d10b225bc28e84570b1e036c4b08e6d077e03bc3578fcf025a241405180af105600841e48913096e0fcc1ae850300c2013c7ad86050176257206dcf370b1e216442e84d705f6058c08c84cd0a4a14ec29c8e050b16044c13e869b120a028c06d89251f9e0d6c7488d990a6e1dac3de882d02ea05e41c387a309da011416787ed03aa16c46ef40db852e04b4415802101b61b0c2bf82151b6d11162728209078a0bec0b184cd0a4a0fec22284f501522524277896089eb14945408a7109df10fc0b780ef0925139610484e50dea13bc29280a912de1c6c7f344ef950e3a5448244e5878a08240b1811907f6111427284ef099a14945988b150a3205bc077883d03e513be34783fb088a214c2c744e587f6058c22282fb023214942728b310a3238ca272c3fb02c6111417d85250a3a1394719896089cb147417d81630a4a02a40b780ef1c2a2a0220ac30305750efe23484cd082a1b3c1df8746894f3cdc49c44978c16025a249c5190b8e3f2c24b8da9092620bc749449f8dea058c14b8224888b044c1ec43e58606376a056c1630a4a14ec0a980ac87b7054c1a243d98a4a133c78881ba84130f941ed820907b23cdc49943d987b20bec1fd8f491ef2190c0b886c515ba2bbc2e383a71a0a337c2f8830306e21d0467a43d992663a5457a420987b60bec1f281190da6082413283d91e6e244a1ecc11905f6386c3b58e791fea03bc3e587ef099a11147a4896107b22522222c2fb099a0fec05480a7037629c454083d98b8e10fc74983a707b108261f2820904533a0479b896e84130f6c08c8e1b0ed236a41f284cd04123d244b789611292241438d8519074e08a2104ce950411105626686cf105e20dc6d4876308f238a40a143dd8b82018422243db87ca0f7449c8f49099a0fec79b8e951ef22c0457f8af90a320e9c2e3843f1a06113457e83c1092e04e41ed43dd87ca24e47a48119099a14e41fd86c51e6e3a547bc8b0115fe2be423483a70b8e10fc1ee8cdf1a0a11342f88afd06060f043348fe287cb0f94206ca8b081302a44ba43e587ca0f121f5c7bd070d09d61ae8265070e3ae43dd84f304e90f961f282fb0e7a2bbc1f58af50e9a10321f5c40905f61cf456e83eb08ba0f7a206cadd08133cdc1ef43eb8d1e0bec39e851d023213341d3859108f2185c35a87eb0b9a2ad43a78a3b060620221f2c6c5076a0f7e17d873d12650f7668187511a190f161dc8938877b184438043b9815229a21dad0010c5e117439543af8c46368a0a9cdc502a50136026815702b20e8e39f875901e90ce635a82ef0d9d0ca64d382ef1c4e26c216bc2670b921b6206ec35701b90aae089827c850720b41468e6a84ff1bd40b18297068a) (q (ReplayFast.packedGroup 6 0xde401e873302ee0bec08c84cd0e7a33ac18181930a5e06ec27287ff1cf23fd40778217015624a210bc6c5076203942f8850b1a2506ee3628aeb146a044c2e483b11dad064e17d873d03262bc451b81130762145c3b08ada82ef026401386c506f200f439981418092045e058898c81f301244d84099804e0fec3628379007a1ccc29c8325013203e425f851b0d1e346c08b82fb023239b467580f301e20c8c15382b10392336465e81950ee61dec3cb87c50422047614786b51f3e156c73983cd0759045e013809901f2013405588ba81f316fc05580b1120103962218a6e81330c9401386c506f200f439982c1052e336404c84750d1e346c07282fb1cda33ac079880506060ac43cb8f15197a1dcc39b8d1281cb02ac4654099823a00e417d84cd19d60c0c2df8b2b149a139429785c90ffe3aec01fc0ef1f8100e62df89d0804f1b141bc803d0e66009c23a868f1a360cfc68b8039013200fc07c82fb0e7a2984054892681331a3c25f8bab0c22159c272847f0d1a2994054892c80731b141bc803d0e66009c23a868f1a360cfc68b84bf0a720c9401c809901ca0bec08c8e6d19d603cc078832305620a9c0e48cbd19b200ec0ca858d1a161dcc3bd87970f8a084411483ac81cb01344d0409980721b141bc803d0e66009c23a868f1a360cfc68b84bf0c22159c2ba81170152247a01cc325004e1a3c25f86c506f200f439982c1052e336401c8b21163a272427282fb0ffe33ac3f7830309ee291201cc1890d8a0de401e8733004e11d43478d1b067e345c28d85670c22183430983f908fe22bc17d8e6d0806108440286b30d621582013c03d007205dc013803f01320bec266873d155a2b7c57081130d6a15d46dc86891b9e2b6204cc9a10b2626b2013c6c506f200f4399851d0282184468b862d07fe06ec17d8119099a33ac059832309ca11040e4819f0ffe026465e8e79004e06547fa87790eb203ec07280e7054233620ddc5f30016044c2628cf301020d1c34485751339050629c81930016044c26284e5195a1fec3ff80d11cf2050417d81190e7a050c559888b0d6a0d6c6ec417780721b141bc803d0e6605dc01f80f905f6133439e8ceb15c20c0c28b84e514621ffc3b085c90fde2b642468689042e2b7a07cc9ad1386056c1ab83470a2e03e201fc9c5007e2b8a0bbc0390d8a0de401e873302ee33cc1a38aee83272bb401f89cc82ef00e43628379007a1ccc0bb86111a2e002c08984c509ca110404087fd0d121f4470e828682ef14740058113098a13943ff87ef1cf2050417d81190e7a16f467583030f1a28dc65e876103d22b6c0fa848c828326cc024c34719e500e63628379007a1ccc01c80490b7e2ca44e08b1716322afc17d81190a2e13941ad854914e61ffc40f838702822902024c6c506f200f439980390a3a05dc3088d170c5a002c2df84c509ca11043fd87fd100e343c06887a30fa21f040c382fb19d60c8c05481c9033e119c65e83cb0092103a0c3c9a50d6a0bbc1ad8121059e05e41c38241133505de00585bf098a139456487fb0ffe201c06887a30fde1f0413a414184be050201cc11d0072345c30885bf163500e608e86c5007216fc4e882fb19d60c0c5268827066104762df8b2c822f18b468b83a314b503e62658591133102363088a86807b023426d813507be00f4026811d1d7e2ad201ec03d011a136c7238453022d00f61ef808d09b604d42a0803d009a3afc08e80f92036245208ec68f0a36394422b883f108e0ba406887e91c36163c0fe403d87be023475f803d022e05dc2c9811d123505de04683df1d7e00f44948117023b023426d85210a9e04342098192822f023426d8e47011a3afc2a0811d02b60d5c1a38593022e002c55f411789b6147c08681931cd216840d8814b0292045c253411d87be150408e854107be023428f810d04d2064c2ec83b30016222423540f981662ab201ec4db1c8e406c2a08459007a164c07c811d81662b7a07cd01b0bb100f622c901b0d8a04741a3803d01f2147455f411d8bb22aba045c6ef1ca20e0470d833702ee0e1419a87050d1617dc08e808b0476061c14940f98d8a1164226803d155e2afc5648ab9078a2b1201ec4db026a147c0868625037639a42f88011106600f434d82a101f10f7e29b808c876b1484229854e809b1a3c28d84bf08d214e435a82ef06b6048419c8e731f7620b41cd802b01a21e8c3f6854302f23fe402643a981ce08446f480f4833b16240ce43a38c22297212bc3051c21066e109834481f333546398ca7196a33bc07380250b1207a407c8dfb0335047e00588be811b095c228859f08a618bc1da808d01560f7a046c41910ca218c4e889bf136a146c347815b06ae394441f884701a20e043f48e1b02ee02340fe8479023a047c1d483a2876b095c290859f08a618bc2ef88cb05f60ed44b045df8156095a2cfc2570a420de4362859f0e563f842ef83df1195177e46582fb19d6258434785df1a3517ce4d28593135d0ed675e8e6c84af095c4e482fb0e7a2b941da8b1b1cda03bc2f4c5251d750ed61bc86c5076a25522efc1631d550fe636289db13a218443478d17067e346a04ac09507f1173e0778fba82eb1dbc0ba45bb898a13922d8c0ef0b4b146c0fe459f8c5e4004229872a8b2f146c728459385de389a2c8c2650709163e08b8efe8b03) (ReplayFast.packedGroup 6 0x98421b843d07450e4e0c98141015a3a540c382f90dfa0c141d642939d2a061a143c767050e0e1a148cf810f7d05863218d010ce2197c3338cf719fa33ec21b843d075103fe1e0843907b903e60058160815b0a444c486c502820f2c0c980f91d2a17c42e68ba1052205c407f86f5015903fe17c83cb0d8a3a542f88f49014e02ac07f4291852203e406d80ab14890a4617d811902820f2c362819301f23a542f884c90b9a018c7838ce30d9a050c25686b1064639e43de86fd05260a5c6778cd705221e5c3d8834c85273a541498af481f303e417c82fb131103e60a0819301f20e4a1d6cceb0c86173467186710ce6197c3338ce1198e339c6728437087a09841d4c5f50747186440887f30c6d0e761b98cdc8727262426485cd007a05dc19bc0ab04ba3a9c07789d11eea272201ec25d13ae27444da8d97066e00f43ff40f9828203e40c943818c2a1fe440d40f985ae018c36680f9030e1324153437b8c42368a16bc0a9144903fe2e683cb076e341407f82d7139a0e9c4e240ff872626b2072c0ff01c90c9e18d837a847304841ad817882831b140c9814104720c9a1bfc261070d09361b887411a0108e626f80791cbe041c05385dd049a02ac11c42878f7e13a47c0414183260a1c2918dc10a82002c0a041878016061a143c28708c905de005817686f70b4466d433f86f60dfc6644287850e0e7219bc0d10ff6365c4e84335814e1e42198c2d119d90ca60c8818f06790a1e14382fb098a064c153c5bf1d4e02ac0778edd1cf21ffc3c38d9716350a4e1368a98850f064c08c825d01f2386c06887fb015602a43c38d9714e509b61ae8e5484bb02ac11fc1130d52020412d423b820e180a114c12106ca3b4a10bc72d19d507f6022873883770d840ca419d833a20da03dc839060a04a40a4865d00f5067673085ba832b145c73f4193804e0ee20c3c0a9015629d20bbc0ab138505a628b878282c302ac4e44141815202ac535411d887e124a08bc4bf1f6103ee347823e81ef14747aa40ed84ce29da072c16901d901ce03980dd82160522059c35b02423ae2052c4550c5d01de349880d0ba101361b98d00807b1fbc7768e1a804f009c206403982e20dca015c51b0d1e3942013c027020e00e40158027026a00f403b80b3009a02940058099162d02ce00580991581029601e8027005600e42df8077814a0ba417c82ef029228a403b891c814b04d405280b30a361a3c0268457156102ce563859315d5029606e80b302b60d1c0b088410f7a3a943f7868904f900e60158027007a0de436283050e5a33ac17c8a4f114e22941828107001620e40a48b1d00e601ac7cd402b804e00ac01c808b156a221444181070b7e058c04c8acb01da2b0c2998a5f157a02bc05184df0bde0082045c039098a139440387c10ffe1fbc3fd87a301a21ad4177808a813314bc3e1408b86b604842b985750a860b3c368838702f21a2c0ab804b0b5a075c120828f0f3206ca01cc593011500ae013803d06f21b14160808b00720a5c3968cd9026a00ac0838cac80572014073879f0e8a03dc07a802b08fd00e6160808b004e0c147828517098a00f41bc86c50e5a223c4488aef19d6041c74488390d1e0be40a484df147601cc0358add00421eb40528ae4804f00e401e8027013203944d3804d0b7e272a072c11905f616fc00580e50d6a03ec0778e6d1fea09b454f40fb80163aec297894d015229d2072c5bf158e2b04736852f1d79026604c8027007216fc07284c509ca201c3e087fb0f460344026818681cb22ec054898a8133131427287ff1cf21fec3d180d1004e00e401e83790d8a05c417d8edd01de02643968ceb0b7e3aec1e48d1b054e0dd47634099898a046473c82fb02863b7429c86b506b63e940c940278072009c01e809901ca0ca204cc09901f6022c4ce40fb898a13943fd80d1009a150c2f9815501c714ac2d94099898a046427287ff1cf20bec0a180610e7a201c3e087ef0ff61e8c068864301c602a413a89148073009c01c82fb0e7a026449980f98152299a071ca5706ba05e41c388fd016a02ec12f80e3089e298a072c2fb0e7a00f4059c0b315c202ac495409985f61cf426681190582190c14b80e509ca1ffc3f78e791dba050c012809919d6336407388050f3e1e843a287f501f61a3c23f8d1b091a1b3c2c382b107aa1acc65e81e90ba1039601e800b163a02c4541403980720b0401e80e501f2022e26284e5100e1f043fe8e1d0ff61ebc068851702b60d5c1a3808a81f3263405488bc81cb002c4e180ab118500e6160803d064a0a5c04c8cd913ae131428b84e50ffa36a401c847f03fa00ac1d44099807a0de4362872c804f00f41bc86c50a721ccc01383fb013203e40a082fb0232133439e8ceb06460724072851b0d1e39b468d80f301e20a9c1588cd9197a06543b9877b0f2e1f1408e880481cb00f436283790e66045c17d873d099a046429c817709ca1fec3ff80d10f4639e47fa85bd01de14bc07286b506b6064e7fc8dd881cb2abc1d880e5155505de36283790e6605c412e411785f61cf41bc817115660d6c27d40f98d8a0de401e8733058205dc23a868f1a3603e417d873d1cda33ac0798303054e0ac478a8cd9197a344c0ce880481f305dc347851b097e026401386c506f200f439980f909ca1ff470e8e51022d05de04c80270d8a))) (q (ReplayFast.packedGroup 6 0xba41a3851b0dde365c71e87fd06a638745618703060e1a3c591432785d213244e4832715860c1c591868f07de165a193c4c1064e1ef473c837b07651326174831f060a2c8c56184bf0d1e0c9c3a5833887df21243e083ef153912b626b8f590e56389216bc11b05ad129e38e8fe689433c9425b449d8a5604260848fe889270d1c2c0838485872ff45fc82c3178d1226323864d18b1057e1fb815e89071bc436040ad8a621aa40898489015a105c385447d8d1e3cc2126c6a5049911ce38f855288cf13243478f2c87f313643954067863e019a1f5ce7907d5054639580ca81fb056c0ca40a189ba3c2a038c15d06d20fe2033c4e10142029c0a8806700e203f40918e4c82a30a740a8413b8276151a0b2c31d02c9119638c82c50dc60e643058faa88b31ad42e74457820e052a22ac125180d114e469800b1269027604e80cc8893041c7bf44398b96251221bc1271061025604a850e883f2a4c4f88361151902460918090883b1c8406544198bda17ac35f8788882303bc70c433581820cd21fcc52507f1103e1098020881b0da41ca44038e4e15521ffc7271f710fe60b780e9821e03a21f7c34706aa0e0a1dcc6bf1c690a4628b84c705220ee21f6c3dd015e028c71b43e789b6391a1efc12507bb041c18f8e4c86db0db40be43db80da03f21e7c1311b290f3626c87171cb90f2638686e30dca16d477d406d824e01b46d6439b82360bd409f433f8d461654371433187363e2a168c33105a20cfc66d43c588fa1224734841709a23d8a007c015001e01fa1ddc6df07ce17c21dcc2ed064d0ece1768fcc876302ec09081788743137c1d0802100da0fb20afc12f02be10721d6c61104ca194a1d4c04f1c61030e22680c28747137426c8466873b243c13389088037005c00d80cc87271724519421f846a1c446d186f3043d0e062629002803300640c1437b81de0dae2928fe8844b058c11241cb8a7e05740e5434d899a0bec367433786d63b32185c30b1d9105fe0ae817e848b14c4122432186f20132114c3591ca905ee35a82f30451030e061858309f213f421484b302f5092e190824a864f0d4c760430d88ba3ce2175c435083d0b9e0b1864a82831d042ac4081828202020c3c4bb030d04be25e812e85af0bd474842a9899229ba0d0c18b034106060538180854f13043af42a18a3a0b9a149c4d30e321a7c18642878b72380a140c1091041036638c80d884ff39ec09e420b8bc6082a13ac2eb070d09763ae8e7901a21ffc12e42738a2e144c597426d9cc2383c12ec4eb09d23c0a126c4d30a4d09262f083ee82d3131c0b44243823205e211dc4c709c907f60ac81fc810314c408986a90102368a104c303041507e61b18aa883e70be41bf41cb88de3e9a047c11905f61b4a045c1910f1501de0368db0809701dc17784c502420d6c40f8387011e022c35a826d04ce012c2a3829509d21944773854280971ad409087fb0ffe03443d187ef1ed605e416786d1069a012c2d690330f6501de262857505de0d6c2b9867f0242207c1c3808b0d6a14e40e585471b2e0a5427484e30a861dac3f787a509321b4416783cf0b0a16ac0eb807683971fec3ff80d10f461fbc13a41b7823207ca0c9c35d120d061e289847882ef11cc23882a082c302142f881ce807f13142e3817708861ffc01f8a6e82831bd43548ec3093a14bc0b1846d0226104424440f9820220e2056c6a902260204385407b8552041c050807a80e70c6c03940918952049c746407d8b923bc2026c003077100e60b181ca800702b411d8193009a02b40a0800300720ba417782fb0dea09747538163048602ac07781cb04fe269404889a08073013401c8141032601f40fc80f881233dd4005407d9d4e03bc05584c91dba058473c800b0f7a2c841368a9c809b00e40c382fb036e0bbc17480ad02820f2c0c986c502e2276c2e3804d0e6215040058373066233e4139807d0122262c19a8ddb094239f44c74187807202b436281870e621504055800b015229e20c3c17119d60c0c126417788860a5201ec52d06f500e6056803d05d211240c98e95015a0a0401e82ef05f60ba419f81770326097400180ad028200e437a8ea702c6090c05580ef039609fc1044039815a0a0401c8330807b064c056803d030e0b5c140817106ea0c9a0c3c0ad007a0a040b8831b050d00f60c98e95030e00f40a081f9032508264d28f75134107e62648161854e0cda01ec1931d2a1194149817106e202b40a081930e820a046658cdd1a02190c26483cb02c200f40fc8cf71c92198c3fd87ff100e33f406887a30fde1f041248275072626aa01ec0a704ba1d0474a803d19f202a41be85db14be2a041dd82090ae9058666e8d010c861bf40b085c50b8607e467b86630cd633f467d85f5070218ca0b0c6fd02c233e2149c0ad03260b5c1494393823205e430280d107ae1fec724437d9cb63b74274878085af000c1818297172a1bd4298816301520f6a149c0ad05020a4a0fcc2811996190c1eb8c7503f232fc2ab80d519390a4e0b88303050f331c1ce837d19b503b62418eb51cd102b616b814107961b1414385f10b9a02b40c98d130e62148c80d84db0a9e1504054800b01da15b2143c193015a3aa41c98193028205c41b887410c86173437e8d0119f2197c333867119fa33ec67b82930bea0be42e684c9050e) (q (ReplayFast.packedGroup 6 0x114e22989368a9f1ad478943ad94f602ec1d64529938e002c4be451d8a3a2c6a20cc5251e46153a144c94500c6231a08fc11f116d08be1178288875314a44b1426b8bda137413540d581aa0ea2135c6950ab1017e0ae8ea2802b0054743405d8b6e09ac02f805c80a30144418405580aa128202ec05d0831160e2c188b880af015c718452d88da14b2250c53f094116467928c068b1f20ac171458d81961354042409b80b2026a294c529129d162621188ec873b0de41ce458795e62b341af8aa28b07242c03188e48b032c740058b348aff002c4a6411f823e231a2bbc00b12a9158e46d84b7929a002c4b242a185423ebc72c44af938625e400589d288f307dc1ca429b84f20a6a0e8c29703a1084676f8210873b09841ce441b88361db21d6c43507590a7e37b829e88cf133423c4091895e0242112c6f5044904ae0c6812a884710c4233441b8fba09321fbc423096d09361fb8576837304cc0dc82e2821b0c7c27086a5021a093420d81490cba158a2bbc4311e79081e36b82068aeb0d544894563a0261b9a27ec6bf060e1b9a003c4fd0a1a001a15bc5630571011e10a82130afe00843618046834b042c0d282b6878310f4770415f878210c40af4573959a293c0d68aa2835f178426e81ae83072ff40c18d2a83a3067c0e885639db60ada0cdc265122505ae099882b02d6066a13ac35904c209d2014c5630bb600a22b6ce1f09c9159e1328906818b0314063802087270e4c57645658856118a151c3190545147e70583388a1f166c2d186e686db0db43714473810a324219bc719066d07162918472814b147c2678f110aee02940e2439b8ade00a204fc09f0a1d027602d84a50a1e0e6c04e4561887a392209dc4c70275156e35a83808a331bd41a2444f86323d420d4cfbf0351107e28c841e8853113c21445599cee1b922aac43f074e025a2a9c277072111de0b183428247053409185fa87f30b94521427784ee09c447c42e7856e17ec0b7801705cd049e479844111d501de0938076853f0a7c34341f98a9e0fe42a941eb88ee1c020a0ce7903d603bc11b411d828204740fc835f06ca28020fcc1f913ed09be2988da280cb05747928f5f00c9086e13788430435150e73c87bd0452244a04dc09b019914ce29185a68a5b134c25b448189022ca425d84c113a5140e03187648377056c0dd44fb8d6a0942265cda70e01126e008808287c70f8c79d446f89361672222c37d15f5109e2b185650c75107e25e8eae85a70b4c16a84ca873714f425284270a1d0df60ce8b2285531fbc73c8ef68533112c79c424b8d1e140a08ec141083d01ee03d811c83b3146c0ec4237899a0e6a0e0c7150381007e391824a803b007c00e41ed8a2a13ea034c0d500d1027e04f844483d7046c42a41dd88b608da0b6c443055104760b1816c80df12fc08e400d801a01ba0edc4350c69068618181a083b312fc73941d7898e0df2064c46f0191007600e8298838f3f440e3805d1029074e0e981d71b4207b40f58c8883af074c6438d2b03de34ca0e9c1d303b207540eb8c8e83b3074c64581dd1a8d074e0e981db03b23232294c43312b1149e7ff88c28a43282c503868f1411142e0cf883489ff1a3c24644d589ae38921a9c35309a9101e089840689f712ec3d644e99f422582271c8790152217226ac15b1f41106e352841a88fb131423e441b89aa106a265c50509fe12da232c3190d422004370846483031c640c044c98a4a154a256c11b05ea3fd473d8ffc873f12b448941c183820e7c40e41c189a60702256c0a914b10fae18b832086f70e2c065418186320e62061ca8b10ee21e419a40039516000c4828e95018621cc43a8334818702ac706832b01860dec38f8a691512060452c437b8a46154c43b88791e4d06060c0825914f503fe1f581428007000c545890513de03fc7068a8881ff0cac2a0804d0e3e068c7f080ff0242264c35a82f51e0e3e1467540ff8016296a001ca8b095a15040018a690e3e39144f7800b14f23f844824003895a296400189ef0262301c05a890506563a540618a8714f609942e3837b01fd000e1bc8003120912b61e68a8889071a6424144878262301a23cc11b0d6a117c6f78424883704342434259878210c4132863104b21f7c20d424d821a09321f4c3e90dcd0ec67ac815086570cac538437b8c622a1a1b6c6bd0d7619ec7c98678864f0d941d84321820e022a0e0c81d0d3e14a463f85d2837f3a9c70c8376825707042d481bf0ae2003409542ef874e32520d3ce7b0765051e028814700fd039e07381a6833b25540c0c1810642284a0c0c955113622740c08335164906060c0819d1635009e37e8026833b06744e486fd097e1a3c1778b1d1b2e1ff43ff8e1d0fde165c19c8ae515860db40138a1285df06744e486fd004e284c26d81070a6e0c9c709419d8dfa1b141bc82fb099a060458d868f0a36009c509819d15ca0c9c2cb837b108e211458e87630fd21fbc256847904fa123458583d50b79060637e80271426227444d8955018206020cecafb033a272426682fb0b7e38ac58d8ac30d1e1ad46cc8f67106e03bc73085e90b762c720cec16706da14dc7168ac3163a2c6c35a82ef033a045a1f7c0c11e190dee2a08b2315f60bec10b889d11360cd44aa432795ca2c94174837b163a0c9c509873d1c4e27241828ac286f7) (ReplayFast.packedGroup 6 0xc5418b830100e215041ff807c80e3279c5278a3b03f601c41b08a2c80fb13fc466407182b616ec0ca87fb1f3a260201ac0a9063225d4011827901620c0418b8071002600d446f81c903f62cd420187270b1a153a01ac8e302b60c0401a880b062e1c9c2bf8195119501c6009893280470c64011403f84c601c2011c023015225ca011c02302ba02c429f801300fa00fc292816f019202a40578315020223dc09b8525011213242a884d50946118460388b3018900fe03e803f062a295201fc07d01620de401f8023016201f405485c90fee3914174892312c2259c4a986b50a2611041c0407d8046057472282e900fa04b4292816f01de1fdc18a8160825b02a4096416184a63eec526412d80460c543fb80b100fa3914174837907f2239c47888eb025a13ea03ec02302ba391429f8013039201f4292816f019202a40578137055e02242a884d50946365460383890b520582044c1c9055e0e2c1c7817f01d2077c0c68089039d04de1bd817c80fb02a4058837900fa03de172894e80fb008c05880130fee147403e86ef0162147417489610d1e127c4178e1d0e0218444aa407d8b92391417489151256249c220855a80470c04011403f85ca2c7a011c0a9007e248401f802300fa0c54800838f0c5e133c295832f0b1602c41558f6307c206c4158801914a501f601f88df007e25c40098317007e231c49781bb12c900fe054807d007e233c2a080b1093500fe03e8923062a0c5c03e88bb00460ba448e811315a214ac01f85bb0ffe1fbc473891703ea13da03ec02300fa18bc217813702da0cbc2c580b1074a1a245108d99105e38743e88a1d01ee284a0b6c0130a82002c2c580b10d1200b44934137862e150405884b680fb01f446d807d024f02c42bf407d826e008c093831505d22374089807d0ffe16ec470407d899a14ac3f7816d1b3201f40fa89e4824f004c1bc8315099a14ac17480b103de0fe4093803f052a1fec3ff80d105ae3dac2688a2e83df07bc4b685490a2a254a0f7c6b50a2e06ec77982e5124d04de18a8023062e044c1748379016212bc29386b5098a232428b848f059a0e0434489871b9e1572011c0a9004500ce4b08951128a0ad4177402392e602a418a801305d2008c568803313fa278c4fa89fb0dde1724347851b091a20bc0588e1d077a27e2019c023006604da0f0ce6d12c104de00580b11231008e0198317026e008c05888e1143a14744b086ef0d6a0ba43478117105e3874380861111ad008e09b80230162002c58d89530d1e00b2011c00b026e1ad417480b10a522c6c0118116826f004c4688013001602c44934033862e004c01980a904e6150424085470ff6034449789211ed6237a019c317062a004c17480a90a8212040f08ad1122a233c491815b0dde13943fe87ff0fde258470e85170a6a1a3c01981171cda11fc2008439026e127c38084910d621acc07985f710da0cc20f0c6b503c207bc470815b06c213a20f7c1ef044a285c7d2897a844b258435a868f04a202c446b41ef8376258428b86b50a821a3c21080b10a4d078649884e50ffe1fbc08b83930da106d656685870ae60b3a0bdc2b1048d01c60d6807082cf0d7c48941479222248c0bd897080e334bc40781b50b5234e46aa8255194100662ac81e118da07bc65b4013802600640388367071606fc12282ad044901c600c80130dea058c7ca401982c6004c37a826f1ce20e2c11583428027051c18a84091c56079c0b3836906523a0c6cd84a309521c9403880a90a4a0cf40b78e250ad215c400982af0e4e17ac00c88708a9f0a2463e44ff91ea002c475433d8a4a058c0b7838904460a9419e4409828e02a420480b10e4a23844b885410016254a204c409015216fc4b04409860210240a3852502c605bc07780a90e4a0ba427f8a1f1fb627fa27fc9730232146c74d44b78b26277a204c147015214dc465409f8a76169c04f4147828e138c25941478632051c0558409041f160450d41478632102450d8409016212da00cc019039e083c0a3883100fd13b64a9843d128d12ce0578d9b096612a42518e8306d20ca405184a088130c04204831909da02a449244ed815213b44b985bf1f4a2582166c5171f8a0b32276c0a9062e232a166c07d05ca271200cc32d0031078e0d682cc83c315640f181e118f112f6467800b1231126e0058ac2888f15dc471427f87220d440ca422f898e046413f84ea83f7277c0dd8ad2802f005c24d41818d420a7c1628319057e06040fd822e86db111c1b64033930226a42e484fe806300cc01882be86db1c8c37485e106d912ae0c8818b056d10e6348860e802300440a4441583223b8a067c71d019d0ad63a484388023053426f8083002200cc2fd421d856a087215dc2bd082a0aea227c31d057d00a60cf8029069d0f8e25e84ec836306c41f142e785ea153a14fc719089d011e0c7804684af3aec173412384ae048a04ec4ab0139034e14f80d30dcd166e49289730a9223e21cbc391072e0c64394407589be01d20b2c6890e4605922cac35d14ad15b628b856c89330bc4281414f8d2e1b0209bc4690a361f1a085c1370d8e126203ac3050252042c03a814e88630e9c2188d0285bf1a3c28d811705be3fca28ec51b0a3907fe2cc81ff0b1d14a629489dc861f04a4187814c8b2725fc00589c88ab331bc66681e91961)))) (q (q (ReplayFast.packedGroup 6 0x105410e86270c3605cc2b7857b04d5005e00080150e32004c0678399005209c400b8baf175a0b140c0829f043a189c02e80228053004c00080150e320e543008376802b00cc0008531002a004c06788e310b221744b48e451c961c7c7db806d00522492019c0010146005400980cf11c625bc42c885d12e6244c05884c512aa02bc78085910ff602d43ed82eb00ca257200ac001002a1c64009839502e202c401989611c1a033c4b7896912aa12ec22084651e0100ce06c829306ed00564b9801502e202c42234015898a000400a803b0026033c4b78033119620ec06887fb1e0200fa019c00100260054489803b12660d8c0ad80cf12de028c271813502520c2c01989611292144c6cb84430b8e1ffc24587cb07c600fe0588954806700cc758403b80260d9c0b18e8f0dea07c200ac0010a6205c400980cf007615040d1871f1f6e02c400a403b80260004067896f12e625a40b889250026022401f83770076015201fc001124a3a9c05880ef12aa065c28a88cb0a92015408381be802b047c01484bd1241000601f80b100021c942a08e45002900fe01f80011c8a238a01fc96912ea00fc28b848512c212ec009806909d61ff46d484ab00861fec068883a8087000407c83670772394c271804280d3000413d88ca808704cc057840e807f25cc4ba80b10002391401a80430162000400986c51c8a00fc1a8836700d23b2405b406992c21a3c034404381620004722803500023914362803f06ce0d4402180b79196238c0ca815b1265010e3f180008067232c42c83da800324944ba80010066010c05b872512e502de292815d02de03bc35a82f51f7601c63fb896080870004019852502ba05bc00982ff0a76010c064806c808702c400981e706d21034021884d01d101b646588591c95010e2b5818b031e15e41948629071a08d201dc2f319b900a600b82f105b617c400980291ade25143a48942806700042a08725016200562238972802303cc078873a800324944b489750086131c009801100760a6c058851710ba25bc489895509661104780861112661ff440086ef02ce387437087010d12000412f827104ee195c17881ad0b8200cc1c686e28003217425989130026004414d896f07be02c40008397073201b447c819f002a0e6c0b9406d83920bc413181ad1a8a0e8c0c14043802200ec1ef88ca8077238c4ba806d002205c40448913007606ec499403b890a258419280b112aa216442d885710ba144c009837909d609b402181950ff61ff442384f102ae056406887d11b52090c19380b712ba01c44b7827906da252401d841f02ca23e2038c51308821844382840506920eac7a9406d8022138c465885907d901a64aa81ed1291015600985528077046c24c40298026005c16d82f100c611ca00bc01304ee0e62008c973002e1fdc4b4803b119e00ec0148010807f004c01f4011802226aa01dc0170a5611d401d88e302360bd435a801319d61ca413c839106a2097413681d7084a20dc3d380ef004a117c6cc82cb02de16140aa819501cd00a600b852b0026044c057816f04ae248c0aa822d04fd005e00b8965002e004402a8acd0052275c59b858702360bd47e1801316563f6c08b80ef105a1e8c17381b5035609c40cf850b040500a600983690052103202ac017024e236a00bc973124a00ec0588071002212040098547002e1ffc1a881408077004446540178026005c014c1f70721005e009839919d60bcc13b4011815e0fac05880110a5609a42354011814602c43db83eb020e02bc009801104f209c413b822d002e1ca41968257057e0d3c0f380e509f200ec2b4842700d210ac2b283a11276349c6b581cd1a6d0046083801307321ca40148013050a1edc02a8377020e1154092804f0021015600987b7020e197433080a301620fac00080af03ce03943e184e30042144403684370972083c4b9892500aa13b42a287fb0f4623dc0a388e080ab1ad44b0805505e623e202ac1d912aa0e9c4a44017802609c411681230bf6137c00b40318c22132c78040158bce175436d86d70daa105415f82b902e605dc2bd81c704020054784803100a9022649288e306ca244a01fc479072100ce0958d308047330465e81cd19d5004e0548319004600cc298815d00261c743118eab0e15004e18a802300663864722801305660abc01f870b046225a46fc81c50b1a128c1dd8c070b52073c47c403f80660c5c0098023015e14c40518e1907161c7c0628d95039602244378f24802700cc01180af1c3202c4722801306f20c5c15980d7018a1c2c118839f01ee25ac47a803f124103de2a080f711f200fc49240d79c320acc29881cb0e1a02241c5885101d103160118e19055e0acc29880a3071e1c1c10f4033804614c401984a70e3a1bcc13c80130c4605ec38540718a2a144c58d403386320c5418b802300e215041648df9038a1c7c05884d70776163416e88f9088e25ac144803280e3008c1bc80b10ac60c044b980f7047e2584289859a806b15fc46d402381520c5418c897511f2008c01a8e45124900d6009802301620c5c49980350fee25cc0ae82e912c23f6c0778e3f12d100d672287f705d2232c4928973023614d428e86b512c211a43478dc905be0764247882d122625541fe87a301ae078a011c0a906320c54011803511ed008e01a80230026) (q (ReplayFast.packedGroup 6 0x138c14e408d89c61df2044c4e3105501ee27185d680f3138c08a406d89c636ba034c4e31b6d0086271802080cf07a46594063875218fc031843b1299018e31f894a80bb1afc1b740558c46000a026c5790ad618aa021c235000500e637a8038807f028c001403b802208e2016c4e30e160cfc29184d9079100ae263811906b60bb412e8142805302c4001401f8152000a000c0010005005e1b8811d1995000e00b899300522a2c754890500522a2c001802b005a21e443b8a67202e2a046cb87fb01a23dac52f8e9f00f609ec00f8a88805b005c4c9402b80522a2c00b88790056217c19a8976805700a4545887900563a84433402b80522a2c298802b1c823fa2015c1070006005c0168a811b2e1ff46d487d10a2600a454580ab005627b44f5841f074e10f4119402d8076219c280402b89be01e43cd4029802e21e443b89051326405c54080290d1e019c5444029920a005c4c9800308ea365c40b87fd01de1f446d48e1d014e02ac53c841f00ba07745384023898a147c2dd4017920a00a40118163002e000c71589ef151204640558a790f0e1fec3fe80d11b521214540802d052e394c1a2835106ce14240bc802b14d100b6540802d002e008c71589ef000602ac53c87870ffa36a43fd80d10a2a1afc08c887902c6131c14b8307056e00fc1a081c303421be428781a8807f0a5c71589ef02c60d441b3833b02f200247cc815314b202d405d84a9094a29ec171842d08520a1a016c017004638ac4f78003015629e43c387fd1b521fec068811909f214ac5408fb3052e29a4763835102f200ae52c80b5017629ec2d78a710056107c7ba8a250d1203bc1df40298046005c0148905009a38ac4f740298046005c0148a2506122412014c90505fa02ac7228003098e27bc53c87870ffe39e476e80ef1049008e00b802314d239140018a6713de241452c877f01a21fec3c380ab14f1008e533802d002e000c0118a8b01fa21e443b8905005227ba011c6fd14ce0de40018905018627bc08c8e1b009a03445448485004500b601683570b2900b61a8801714ce0d541e789e8803306140c482c68023011407880250f4611a408d80110e861d543cf802d04820064167402d8f0a01143d180bd007e1fb416783c3005900fe3cf87850d6e1ae414782c7005b07540d94019858e1adc1474017802e29a452f8019151224140558003098e29e428a85470ffe39e41d980ef05da029c016803f150214ac26980ec807f000c263811b14f214542a387ff1cf2050c5388063144a11d41d38f79063a337a016c0a705da000c263811b14f214542a387ff1cf2050c03083b30ffa38743e887fb01a213742428a81078e29ec219823d1b4a182c1d2802d00ba2a2c06185310d42368c7d489ee805b116c124401994d2000c00c8a811f4a2a2c482801f90ee21e419a804d13dd00660018019120a030c02589ee8033000c14885bf14cd005e00180170032297c533801f150200b454581bb0fee27ba016c01f150214ac17a80030fee27bc0168e390d1203bc021401f8006365c7d287fb0ffe2a2c0688e791ed608dc20889ee8033297c08d803f0006131c54489ef0fee2a042898d970ffa1ffc3e88da91c3a39e418c806905e2289400f805508f6205c09e83a50d12018400c405582ba03bc74e805480d3000c6cb87ff1cf21ff470e87d1098e04fc67580ef0e321c8c02acfef1516017453c403f802e297c02a803f150101560018d970ff603447d44017802e21e443b89ef06d21fc4482403f890a2a2200bc003098e005c54584e50ffa38743e88055007e03bc75d852f1fee2a045448a7900ba0a8c482405d8006145c543808d0882025c27381ea807f005c545805514be000c26384e50ffe39e428b8edd045e0ba41788a25151200fc0308003098e13943fe8da90a2e11ec40b83a50d1200662588a711eea006453c405580060154077847d007d01560018ff715023e9452f40178232058c001853114be18040b78a8901de0bd47fa8e7902261ffc00b4043878a3dca01fc5bf150100ee0ae852b021205bc430885f02060fba019c2d11ca6374442540318a62125c6d1402b85ee140a009c4bb0a2600c2001c0191506004c5348525120a3adc541801314d21c940528a8115122a0c195800314f203ec543401981562412009c9051506004c5448019132610745438a5907ce136443b8879000602ac05f844d14f20eb44f740199506004c54484d910ee21e4001801914ce2414055830d1c8e29e454382a11e4e27ba00cc87710f2004c544801905d20bdc1768a2514be0a5c07c86bf03723c3448240199506058c0098a8909b214944828e251c8e00ac0b780e101be0c7436e82af00322892015ca8300061bf4055830d0c5a29e478d8a8680270de401982fb0056299c009804d1209004e0b18a830026149400189ef1c5605bc22c8a5e805700cc17d8a8300261494001873d005627bc423815d0fd216c40b740338066058c36283791506000c37e899309b60f9c0a88e3f004e0ed422e810513de3d7422a40339506000c009868f0d8a0de437e832b1326136c0a883b506fa299c12587c909e900a605380c1026203e478b40238ff6005e6cb8a80802b0c74069401395020cac1e5862f02260cbc20983d8800302a400a80170002004c38c839506d20cdc1cc8271019e1a841628181053e) (ReplayFast.packedGroup 6 0x25d424289611b2e1fec0688e590ffa36a425d83070a2e0b0442d804f052e0adc01983511e06090c0ab8159004a0bdc47c402582321d940b48cd3004a01140c48210809f03b46cb87fb01a2009e72c8932804725cc0768975004e238c00ec0ed003a25d402788cb000212744b0802307be25ca011c68f004625a2027c01d12ea0bb408d891306b201744b484c704761fec3ff88070f461fbc73c87c102860e1c114827500c2097c4b788f9019201cc027897280bb0bb40ae801b06d625bc07180ef0452258405387bc803b007449240578aea24ca024c0ef0226078200ec13112ea38ac60380ed009225cc02e805712660d1c5cc8cf3003a010e00d8968803b04c429f80c100e21364014801d0086118202bce2b126603b44ba8131180e01244b98e2b00ba015c0338961097615041e783510dde0d1c67980c1092615b41ef868904be03b44898261015e23e418880870bc60324104406782ba14ac269816f012601e2024c0ed02ba038c0244057860e1662027c31d041501264b080490d1e25d2024c9610092365c40387c10d8a150406580f9079e0d440988c07102e03bc0338021009e31f4465813901c20e1c489830304c223e2024c0490002232c17d852500361b1402b80df03ca13542a88ceb00d60c0c2e383bb1a2501263628967004e236c715892b01960122036c6a904b6101c20b823e8017041c036816e8003000400540ed800224e200bc001002d026e000809a80bb000402e40e18002085a001c0010005037e00081f881b7000422240098002002206cc0010515032e000872c8183000439740bd80021cc205dc00106e5020e000832280ef00041ba407581920c0c15f40678ad6062c2be86ad00cd01b6083832100ee01b403a808301d901ce173845f07ea1092034ce2f089201cc034406b803e2522034c06b00d9011e35f8297060e03cc0b1816f020200dc01f8307052e1afc0b18097008e02f40de8068814f39e426083b2814300041b7408d8982146c046402d8d420c74016404f81f21154083804e812f02bc06c40918242131c176820c8107058c110407d8192113a038c0010a4a07e2033c1910579006e000800b00ce002c465801b0a4a00a42a0854d127225244aa88e300e20a644ae891306ba020a038c05f1271019e39080da80bf25cc07d88e280af0004395405399c6019c6384051814a0d2a010c02f01260082026c333091230243228c1080830104228875a808714f41fb401d89ba028402b401786ea0ab46eb400b89b6005c005801d1dea0f9c06f80a701c2010c04b8456808701340214017820e005c292816f1d7e017a00bc01709b6002c0148051063605f40388ef503ca02442a08ccb00a601f2038c0cb07ce36fc18d805186420142029c2671271002e04880cb07ce054407b866b0086002c028c10709b6149429d816f0cc219740a480bb00a1010e0c5818f0085002e00583e70122054422e83b109b6149429d810700e238ba005c00b002f041c29b8ebf0181002e048815100520ec42ec83e7019619ac07b845d0036150429b8ebf00a633fc00b8afb0a42002c581401781960f9c33880f708ba006c32180168123149418f81071c5e0f74045850d0176024206dc01b0052150406d40f787ce19dc06540db9196036c22940e9873a099407b40dd9196046408d88ce809f0c1404980bb02920086027802080a3014403640d9807e008203fc05100fd028e051836a817700bc06e40b7898e069c11d40b18d120a9a056c4c30781026e7a480ac805b1c5c0164059831a0162046c30301d1001e0008006810702ec20d824280a7089c15880d8802f0de41b881071c7e143408e84db0a4a005c67c80af011a02440a5804f00a632742ab8cbe80e3141c02f8129061e052c0a6802f01060b5421b401b8a4a3d646dd801b128a01c400d87f7000224e47ac896106d603bc34785a5097e36a43f2882f108a0ce42cb8add1c562af2038c01b01fa1c6c7ac8946803703f438d8975007e01c401487f71eb20dac01b83b7000224e42928dbb0036106404d80c710b202da04dc09b12a210c44ad409b86fa108c4ae401b80e203f41b580370a4a36ec0148671089619ac33b801b0086063c058809b01aa08140e7810280370dac01b818b0162006c06a80c9055e074c081c8eb0b1223d207ed00112c23d644a480fd0052000449c819d0a4a15442518c07016a0dac077812f0fc21f6c12685251f7a257207ec0290a4a3d647de8dbb200214942a884a3180e02d44b0836b01de25144a8815f12b5006e00d805881f7002c1be40db86fa238c06d8972816f043c080802080b3024c02c802080f3044423680790162016c05b405d896a01746ca40f7803e2392061c6f508ed02ae70b8186808f1afc18380c3052e0cec0a780ab008d03ce28786a30571030e14b82e11ca6030c04440ad815a121439840038576000a003c007000503c61d7800281db069400140e983a2000a073c54b0005011e0238002815702ac00140e58432000a06cc24700050236046800281af186c00140af815e000a069c2230005033e10a80028193067c00140c58c4e000a061c213000503061b5811c802b138c00a40bf89c607fa05ec4e30b1d02de27184a08163138c2c8404789c6011a055c4e302d5019627180648153138c73b40a589c63c92048c4e30121028e27180e8812f))) (q (ReplayFast.packedGroup 6 0x79400088cb01da0bec29d803f0052058c298816f006e1bd4299800d1b460ab428c80170c7a033c069809f00a21994238804d124a016403d8eab01d20b0a006c6f501ae051404a8519054a2e52005c0070012000c706854101da00a4715805e800f000c0048163000e09bc0a28519052e000c004800704de051400580770185002e00180090a6200e40b1816f000e09bc0a2851901d6025c06280d701e200fc01480370dea14fc02880a5018e003404e802100b2118c2ff80630c7a0254054852d17aa11bc63b8c51171a093c1f98e9f002a160a003c0090d4225cc00185bf12c200240b18e9f0a621a24014816f01de001c40b8034800f232c005806b0006002407681991f9e25a400480030102258423482fb0a6a36e46cb87fb0ffa1ffc3e887ef1cf20d34233868915a200f400389188017232c007868901da0bec266800300123d0c005400f8d8a0024001800d9ce209bc02a80bc801706644b08fcf0d9e20dc7308d9712d1001e21e81ed074e1a240184005815e00fc0324003800603b40028969000e232c2638009090a1a844b08d970ffa1ffc6d48e79001623e418e80e501de0ecc492831100d604bc013400b800a25a4001848512c2365c40387c1000e232c07682f71226015c1bf4003800e232c00489730016258400188f91e8601ac15487bd001d000e001800b12c2002408986a900e9000e0058961000e232c076897305f600144b480090abe24947e7811b1e8601ac35481130052000c06d828d0f521582005c007119603b44b982fb000a25a42898d970ff61ffc3d187ef0016157c4928fcf023612b40a08d99059603bc0418689051a032415e400b800e232c076800512d2365c40387c105f6216407c800b00d600441818057070e032412f819b12de17940068096802300144b48d97100e1f0447c800f81da244c02b81f2801703b46cb87ff0fde0bec15488f900163f0424680ef001d002e0768d970ffe0aa447c8e790fde144c17d84c7001604ec0a180ef04fa003e3448074801711a4263853507aa0f441eb80ab02160f4a003c00711c63a840044007800a24cc4b4885901da0024298800f124a0044465800b12e6397c7448e2f00d2258426f88f91b2e01ac17c85cd0ffe1fbc27780068017001449980111196003c49280ed12d2002414089611b2e1fec3ff80d10f96386c24a80090502258418984e112d214c424186a109fa002c01485c100d602b44aa401192d203b472c80d10ff600246cb806d12c1003e076896910b20024733804b01a225cc3fd8d9712c2070404d400581da00242a0801b00020794465800f02e2001442c89331cb203443dc8011124a3b9447c802d0052017a008c001119603b400d81e500120f344b9819b011d003e42c88e30146028400088cb01da0024706897305f60dac077801b03ca21640518351001e066c299838700d61ef42e38fc0801f00a424380090126033402d801b03ca244c4ae863101aa03b40cd80b506d638344b980db03b609642e0806b09ae0fc437583cf0a7614c40368f350082141416982d905710026004892501da00441768975003a238c713893302c600bc42b8009026a037442d800f0d12038c4b0851b003238544b4801b005207944aa861100261c04279819b0165004e26082ed107e211c42480d10ec61f5c3e082391d2e050c2aa8ee503f9003e00880e3001d004600480ed003a25d4465801100462494471812100960d6c4b98107090a02644b089550976365c7d0881f0ff613cc0ab815901a208e4009868901ce23e413a8912802712144b0885710b6004c055881703da25bc1d283ab00d603d40d7875712ba02e439a4023919600044b44011919600044b488cb001203b400e892511c624cc025835312e604344b0400f8012249401380ed12c213044ba800f005e0d1c0128119004600cc42d801912d202bc176851b07f61844015801080670bb40598e5b04ce03bc03e88f88057255426c8961098210bc21a843f12ba01ac3da8061033603fa008c15909e2215c17684c1023214e442d85430766050c20587cf0fb203443e0823900220e1a012c0ed12ea216c012801900650096004892480330bb41ad84c10a723e846cb809104da02dc01581590ff61e9c06880190075008e07682ed098204d4004897512e61a3c02486b506720a0c001400f92c200240768023004a003c01780ed1c7a00ce02181e4804b00bc08c89750a3603b40128175070a13cc3dd8e1d0e0a1844013c02912a900960178025004d00be00480ed06b6064a013c4c1023214e400480ed10b60e0c42087b90f7a05640688e79048604fc0a1892510ae0042012c0ed00120bb42b34023801203b4703800f85da2492004c02512d225d4011848512c2146c13d88cb060e007401380610012213c0458415023203bc0584009805e136472b852504f60c1c35f8033010a0fa400780f9001201fc0448507017e0ab40b7403381f21afc01940278046388c18380f90d7e00740138045006700cc04b80bb07c901161038414804f008c0768e2304f6232c18380270316105442886d705ee014a013c0ed0046006c183801d00660364013403389b214940234025803a0094471402781760b42012c02304f6232c076848512c2365c3fd80d1004e00944ba8023090a258413d8d970ffa36a404688ca804b008c13d88cb01da) (q (ReplayFast.packedGroup 2 0x3b40f282fb001a01ac002862f12c201bc06d4005800e002400180391c1a03b44b980011196058c298816f01de0bec00d81e500163f3c006806b1d2620dc3b181b700521184007826f018a086c4b0806f000a235a007c03f02c614c40b780370dea00e40328016801b001c0048003007238344b9800b0036) (ReplayFast.packedGroup 0 0x1f001214c4001816302de03bc01480070036000470688cb12e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23089 : (runProg 6 (evenMask 217) (s23089,get4 s23089 0) p23089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1036,Z5258,Z1036,Z1036⟩,⟨Z1949,(R Z6460 u94 94),Z1949,Z1949⟩,(R u113 Z2714 113)⟩,⟨⟨Z189,Z4506,Z189,Z189⟩,⟨Z1246,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1246,Z1246⟩,⟨Z2202,Z6781,Z2202,Z2202⟩,(R u113 Z2921 113)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4807 u8 8) u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1440 90),(R (R Z5785 u63 63) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2321 109),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z775 u80 80),Z4940,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1636,Z6208,Z1636,Z1636⟩,⟨Z2522,Z7818,Z2522,Z2522⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,(R (R Z5312 u63 63) u127 127),Z1122,Z1122⟩,⟨Z2021,Z6524,Z2021,Z2021⟩,Z2774⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4694,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1306,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1306,Z1306⟩,⟨(R u107 Z2229 107),(R Z7117 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u43 Z531 43),(R Z4846 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1457,(R (R Z5834 u63 63) u127 127),Z1457,Z1457⟩,⟨(R u109 Z2357 109),Z7429,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3307⟩,⟨⟨(R u90 Z923 90),Z4994,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6274 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2556 113),Z3561⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,Z5391,Z1154,Z1154⟩,⟨Z2063,Z6612,Z2063,Z2063⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z331,(R Z4745 u8 8),Z331,Z331⟩,⟨Z1360,Z5682,Z1360,Z1360⟩,⟨(R u43 Z2246 43),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z589,(R Z4871 u8 8),Z589,Z589⟩,⟨(R Z1515 u94 94),Z5972,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2435,Z7608,Z2435,Z2435⟩,Z3324⟩,⟨⟨(R Z984 u87 87),Z5030,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1789 43),Z6340,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2628,Z3619⟩⟩,⟨⟨⟨Z141,(R Z4064 u22 22),Z141,Z141⟩,⟨Z1206,(R Z5456 u22 22),Z1206,Z1206⟩,⟨Z2098,Z6690,Z2098,Z2098⟩,Z2873⟩,⟨⟨(R u70 Z395 70),(R Z4782 u8 8),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1409,Z5727,Z1409,Z1409⟩,⟨(R u107 Z2278 107),(R (R Z7356 u16 16) u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3099⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1584,Z6120,Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R Z7739 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3434⟩,⟨⟨Z1001,(R (R Z5056 u63 63) u127 127),Z1001,Z1001⟩,⟨Z1875,(R Z6400 u64 64),Z1875,Z1875⟩,Z2671,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1040,Z5274,Z1040,Z1040⟩,⟨(R Z1966 u6 6),Z6474,(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2731⟩,⟨⟨Z194,Z4522,Z194,Z194⟩,⟨(R Z1250 u87 87),(R (R (R Z5507 u22 22) u63 63) u127 127),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2206,Z6801,Z2206,Z2206⟩,Z2946⟩,⟨⟨(R u78 Z498 78),(R (R Z4816 u8 8) u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1444,Z5791,Z1444,Z1444⟩,⟨(R u109 Z2325 109),(R (R Z7381 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3195⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4951 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1656,(R (R Z6236 u16 16) u80 80),Z1656,Z1656⟩,⟨(R u49 Z2526 49),Z7837,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,Z5358,Z1128,Z1128⟩,⟨Z2044,Z6552,Z2044,Z2044⟩,Z2781⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4714,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u90 Z1341 90),Z5653,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2234 107),(R (R Z7184 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u107 Z548 107),(R Z4853 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,Z5854,Z1468,Z1468⟩,⟨(R u109 Z2361 109),Z7479,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3311 u127 127)⟩,⟨⟨Z932,Z5000,Z932,Z932⟩,⟨Z1746,(R (R Z6288 u16 16) u80 80),Z1746,Z1746⟩,(R u49 Z2576 49),Z3579⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,(R (R Z5402 u63 63) u127 127),Z1158,Z1158⟩,⟨Z2082,(R Z6628 u64 64),Z2082,Z2082⟩,Z2847⟩,⟨⟨(R Z347 u87 87),(R Z4749 u8 8),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1382,Z5694,Z1382,Z1382⟩,⟨(R u43 Z2250 43),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3067⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4875 u8 8) u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5992,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7648,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3328⟩,⟨⟨Z989,(R (R Z5035 u63 63) u127 127),Z989,Z989⟩,⟨(R u107 Z1819 107),Z6356,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2646,Z3653⟩⟩,⟨⟨⟨Z173,Z4238,Z173,Z173⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R (R Z5472 u22 22) u63 63) u127 127),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6708 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878⟩,⟨⟨(R u65 Z434 65),(R Z4790 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R (R Z5737 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R (R Z7360 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3103⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1601,(R Z6136 u94 94),Z1601,Z1601⟩,⟨(R u113 Z2509 113),Z7754,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3462⟩,⟨⟨Z1005,(R (R Z5208 u22 22) u87 87),Z1005,Z1005⟩,⟨Z1882,Z6420,Z1882,Z1882⟩,Z2675,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1065 u22 22),(R (R Z5284 u63 63) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u70 Z1976 70),Z6482,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2748⟩,⟨⟨(R u1 Z213 1),(R (R Z4552 u63 63) u127 127),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1276 u26 26),(R (R (R Z5531 u63 63) u87 87) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2218 43),(R Z6847 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2963⟩,⟨⟨(R u78 Z503 78),(R (R Z4824 u8 8) u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1448,Z5812,Z1448,Z1448⟩,⟨Z2329,(R (R Z7388 u16 16) u80 80),Z2329,Z2329⟩,(R Z3209 u94 94)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4962 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z6248 u16 16) u80 80),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2531 49),(R Z7851 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1137 70),Z5365,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2050,(R Z6572 u94 94),Z2050,Z2050⟩,Z2797⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4720 u63 63) u127 127),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1348 90),Z5658,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2238 107),(R (R Z7295 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u107 Z557 107),(R Z4857 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1475,(R (R Z5862 u63 63) u127 127),Z1475,Z1475⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7523,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3315 u127 127)⟩,⟨⟨Z958,Z5007,Z958,Z958⟩,⟨Z1768,Z6296,Z1768,Z1768⟩,(R u49 Z2591 49),Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3986 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1162,(R (R Z5414 u63 63) u127 127),Z1162,Z1162⟩,⟨Z2086,Z6662,Z2086,Z2086⟩,Z2859⟩,⟨⟨(R Z351 u87 87),(R Z4773 u8 8),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1391,(R (R Z5704 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u107 Z2270 107),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z616 u80 80),(R Z4880 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1572,Z6012,Z1572,Z1572⟩,⟨(R Z2484 u80 80),Z7678,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3352⟩,⟨⟨Z993,(R (R Z5046 u63 63) u127 127),Z993,Z993⟩,⟨Z1847,Z6372,Z1847,Z1847⟩,Z2651,Z3672⟩⟩,⟨⟨⟨Z178,(R (R Z4312 u63 63) u127 127),Z178,Z178⟩,⟨Z1238,(R (R (R Z5480 u22 22) u63 63) u127 127),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6769 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2883⟩,⟨⟨Z463,(R Z4794 u8 8),Z463,Z463⟩,⟨Z1421,Z5743,Z1421,Z1421⟩,⟨(R u45 Z2310 45),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z724,(R Z4901 u8 8),Z724,Z724⟩,⟨(R Z1621 u127 127),Z6152,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2513 113),Z7763,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3467⟩,⟨⟨Z1009,(R Z5225 u87 87),Z1009,Z1009⟩,⟨Z1887,Z6436,Z1887,Z1887⟩,Z2679,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1090 u87 87),(R (R Z5302 u63 63) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2006,Z6496,Z2006,Z2006⟩,(R Z2758 u22 22)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4608,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1283 90),(R (R (R Z5541 u63 63) u87 87) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2225 43),Z6874,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u43 Z519 43),(R Z4841 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1452 90),Z5824,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2334 45),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3303⟩,⟨⟨(R Z906 u22 22),(R Z4971 u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R (R Z6258 u16 16) u80 80) u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u113 Z2551 113),Z3555⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3864,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1150,Z5371,Z1150,Z1150⟩,⟨Z2055,(R Z6592 u94 94),Z2055,Z2055⟩,(R Z2834 u127 127)⟩,⟨⟨Z318,(R (R Z4737 u8 8) u87 87),Z318,Z318⟩,⟨(R (R u90 Z1355 90) u94 94),Z5674,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2242,(R (R Z7303 u16 16) u80 80),Z2242,Z2242⟩,(R u43 Z3019 43)⟩,⟨⟨Z579,(R (R (R Z4867 u8 8) u63 63) u127 127),Z579,Z579⟩,⟨Z1503,(R (R Z5871 u63 63) u127 127),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7577 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3319⟩,⟨⟨Z970,Z5023,Z970,Z970⟩,⟨Z1780,(R Z6316 u94 94),Z1780,Z1780⟩,(R u113 Z2614 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4046 u8 8) u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1166,(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),Z1166,Z1166⟩,⟨Z2093,Z6678,Z2093,Z2093⟩,Z2867⟩,⟨⟨(R u70 Z383 70),(R Z4778 u8 8),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1398,Z5717,Z1398,Z1398⟩,⟨(R u107 Z2274 107),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3091⟩,⟨⟨(R u45 Z633 45),(R Z4885 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1577,(R Z6028 u64 64),Z1577,Z1577⟩,⟨(R u49 Z2491 49),(R Z7701 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3417⟩,⟨⟨Z997,Z5052,Z997,Z997⟩,⟨Z1858,Z6384,Z1858,Z1858⟩,Z2666,Z3679⟩⟩,⟨⟨⟨Z185,(R (R (R Z4368 u22 22) u63 63) u127 127),Z185,Z185⟩,⟨Z1242,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1242,Z1242⟩,⟨Z2176,(R (R Z6774 u16 16) u80 80),Z2176,Z2176⟩,Z2891⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4798 u8 8) u63 63) u127 127),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1431,(R (R Z5760 u63 63) u127 127),Z1431,Z1431⟩,⟨(R u109 Z2315 109),(R (R Z7372 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z749 u16 16),Z4932,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1625,Z6180,Z1625,Z1625⟩,⟨(R u113 Z2517 113),Z7798,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3493⟩,⟨⟨Z1023,Z5250,Z1023,Z1023⟩,⟨Z1939,Z6450,Z1939,Z1939⟩,(R u49 Z2688 49),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1037,Z5266,Z1037,Z1037⟩,⟨Z1955,Z6464,Z1955,Z1955⟩,(R u113 Z2720 113)⟩,⟨⟨Z190,(R (R Z4510 u63 63) u127 127),Z190,Z190⟩,⟨Z1247,(R (R (R Z5502 u22 22) u63 63) u127 127),Z1247,Z1247⟩,⟨Z2203,Z6788,Z2203,Z2203⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z492 78),(R (R Z4808 u8 8) u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1441 90),(R (R Z5787 u63 63) u127 127),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2322 109),(R (R Z7377 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4943,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6216,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7826 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u70 Z1124 70),(R Z5324 u22 22),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2029,(R Z6532 u64 64),Z2029,Z2029⟩,Z2775⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4696,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1335 90),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2230 107),(R Z7136 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u107 Z542 107),(R Z4847 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1464,(R (R Z5836 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u109 Z2358 109),Z7449,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3308⟩,⟨⟨(R u90 Z924 90),Z4995,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6276 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2557 113),Z3572⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1155,Z5393,Z1155,Z1155⟩,⟨Z2066,Z6616,Z2066,Z2066⟩,Z2840⟩,⟨⟨Z335,(R Z4746 u8 8),Z335,Z335⟩,⟨Z1362,(R (R Z5686 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u43 Z2247 43),(R (R Z7322 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z590 u16 16),(R Z4872 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1516 u94 94),Z5976,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2456 u64 64),Z7623,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3325⟩,⟨⟨(R Z985 u87 87),Z5031,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1801 43),(R Z6348 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2636,Z3620⟩⟩,⟨⟨⟨Z161,(R (R Z4117 u63 63) u127 127),Z161,Z161⟩,⟨Z1208,(R Z5457 u22 22),Z1208,Z1208⟩,⟨Z2099,Z6692,Z2099,Z2099⟩,Z2874⟩,⟨⟨(R Z404 u80 80),(R (R (R Z4783 u8 8) u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1410,Z5728,Z1410,Z1410⟩,⟨(R u45 Z2298 45),(R (R Z7357 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3100⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4894 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1586,Z6124,Z1586,Z1586⟩,⟨(R u113 Z2506 113),Z7744,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3437⟩,⟨⟨Z1002,Z5196,Z1002,Z1002⟩,⟨Z1876,Z6404,Z1876,Z1876⟩,Z2672,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1041,Z5275,Z1041,Z1041⟩,⟨(R Z1967 u6 6),Z6476,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2734⟩,⟨⟨(R u1 Z206 1),Z4537,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1252 u87 87),(R (R (R Z5508 u22 22) u63 63) u127 127),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2212 43),Z6819,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2947⟩,⟨⟨(R u90 Z499 90),(R (R Z4817 u8 8) u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1445,(R (R Z5795 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u109 Z2326 109),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4954 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1658,(R (R Z6240 u16 16) u80 80),Z1658,Z1658⟩,⟨(R u49 Z2527 49),Z7843,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1131 70),Z5361,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2046,Z6560,Z2046,Z2046⟩,Z2783⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4716,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u90 Z1342 90),Z5654,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2235 107),(R (R Z7186 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u107 Z551 107),(R Z4854 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1471,(R (R Z5856 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7502,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3312 u127 127)⟩,⟨⟨Z936,(R (R Z5001 u63 63) u127 127),Z936,Z936⟩,⟨Z1749,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1749,Z1749⟩,(R u49 Z2578 49),Z3582⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1159,Z5403,Z1159,Z1159⟩,⟨Z2083,Z6640,Z2083,Z2083⟩,Z2850⟩,⟨⟨Z348,(R (R (R Z4750 u8 8) u63 63) u127 127),Z348,Z348⟩,⟨Z1383,(R (R Z5697 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u43 Z2251 43),(R (R Z7335 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z613 u80 80),(R Z4876 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5996 u94 94),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨Z2478,Z7662,Z2478,Z2478⟩,Z3335⟩,⟨⟨Z990,Z5042,Z990,Z990⟩,⟨Z1837,Z6360,Z1837,Z1837⟩,Z2647,Z3654⟩⟩,⟨⟨⟨Z175,Z4240,Z175,Z175⟩,⟨(R Z1223 u22 22),(R Z5473 u22 22),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6712 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2880⟩,⟨⟨(R u65 Z440 65),(R Z4791 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,Z5738,Z1418,Z1418⟩,⟨(R u45 Z2306 45),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3104⟩,⟨⟨(R u109 Z664 109),(R Z4898 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1604,Z6140,Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R Z7758 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3463⟩,⟨⟨Z1006,(R Z5213 u22 22),Z1006,Z1006⟩,⟨Z1884,Z6424,Z1884,Z1884⟩,Z2676,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5291 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u70 Z1982 70),Z6484,(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2751⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4574,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1278 u26 26),(R Z5532 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2222 43),Z6863,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R (R Z4825 u8 8) u63 63) u87 87) u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1449,(R (R Z5813 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u45 Z2330 45),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3210 u94 94)⟩,⟨⟨Z883,(R (R (R Z4965 u22 22) u63 63) u127 127),Z883,Z883⟩,⟨(R Z1673 u94 94),(R (R Z6252 u16 16) u80 80),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u49 Z2532 49),Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u70 Z1140 70),Z5367,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2051,(R Z6576 u94 94),Z2051,Z2051⟩,(R Z2809 u63 63)⟩,⟨⟨(R u70 Z296 70),(R (R Z4730 u63 63) u127 127),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u90 Z1349 90),Z5659,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2239 107),(R (R Z7297 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,(R (R Z5865 u63 63) u127 127),Z1477,Z1477⟩,⟨Z2382,Z7526,Z2382,Z2382⟩,Z3316⟩,⟨⟨Z959,Z5008,Z959,Z959⟩,⟨Z1772,Z6304,Z1772,Z1772⟩,(R u113 Z2602 113),Z3601⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1163,(R (R Z5416 u63 63) u127 127),Z1163,Z1163⟩,⟨Z2089,Z6664,Z2089,Z2089⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z352 u87 87),(R Z4774 u8 8),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1392,(R (R Z5706 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u107 Z2271 107),(R (R Z7343 u16 16) u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z617 u80 80),(R Z4881 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1573,Z6016,Z1573,Z1573⟩,⟨(R Z2485 u80 80),(R Z7681 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3357⟩,⟨⟨Z994,Z5048,Z994,Z994⟩,⟨Z1850,Z6376,Z1850,Z1850⟩,Z2659,Z3674⟩⟩,⟨⟨⟨Z181,(R Z4354 u22 22),Z181,Z181⟩,⟨Z1239,(R Z5482 u22 22),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2884⟩,⟨⟨Z474,(R Z4795 u8 8),Z474,Z474⟩,⟨Z1422,(R (R Z5746 u63 63) u127 127),Z1422,Z1422⟩,⟨(R u45 Z2311 45),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4902 u8 8) u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6156,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2514 113),(R Z7772 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩,⟨⟨Z1016,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1016,Z1016⟩,⟨Z1888,Z6440,Z1888,Z1888⟩,Z2680,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1091 u87 87),(R (R Z5306 u63 63) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,Z6504,Z2017,Z2017⟩,Z2769⟩,⟨⟨(R u65 Z232 65),(R (R Z4646 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1284 90),(R (R (R Z5550 u63 63) u87 87) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2226 107),(R Z6877 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u43 Z522 43),(R Z4843 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1453 90),(R (R Z5827 u63 63) u127 127),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2335 45),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3304⟩,⟨⟨(R Z907 u26 26),(R Z4973 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2552 113),Z3557⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1151,(R (R Z5372 u63 63) u127 127),Z1151,Z1151⟩,⟨Z2057,(R (R Z6600 u64 64) u94 94),Z2057,Z2057⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨Z320,(R Z4739 u8 8),Z320,Z320⟩,⟨(R (R u90 Z1356 90) u94 94),Z5676,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z7305 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z586 u16 16),(R Z4868 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1507,Z5960,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7584,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3321⟩,⟨⟨Z971,Z5025,Z971,Z971⟩,⟨Z1781,Z6320,Z1781,Z1781⟩,(R u113 Z2616 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4047 u8 8) u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R Z5446 u22 22),Z1167,Z1167⟩,⟨Z2094,Z6680,Z2094,Z2094⟩,Z2868⟩,⟨⟨Z386,(R Z4779 u8 8),Z386,Z386⟩,⟨Z1399,Z5721,Z1399,Z1399⟩,⟨(R u107 Z2275 107),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3095⟩,⟨⟨(R u45 Z634 45),(R Z4886 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R (R Z6108 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u49 Z2492 49),Z7708,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3418⟩,⟨⟨Z998,(R (R Z5053 u63 63) u127 127),Z998,Z998⟩,⟨Z1859,Z6388,Z1859,Z1859⟩,Z2667,Z3680⟩⟩,⟨⟨⟨Z186,Z4470,Z186,Z186⟩,⟨Z1243,(R (R (R Z5493 u22 22) u63 63) u127 127),Z1243,Z1243⟩,⟨Z2177,(R (R Z6775 u16 16) u80 80),Z2177,Z2177⟩,Z2892⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z4799 u8 8) u22 22) u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1432,(R (R Z5767 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u109 Z2316 109),(R (R Z7373 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3153 u127 127)⟩,⟨⟨(R Z772 u80 80),Z4933,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1626,Z6184,Z1626,Z1626⟩,⟨(R u113 Z2518 113),Z7803,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩,⟨⟨Z1028,Z5252,Z1028,Z1028⟩,⟨Z1943,Z6452,Z1943,Z1943⟩,(R u49 Z2694 49),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1038,(R (R Z5267 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1964,Z6466,Z1964,Z1964⟩,(R u113 Z2725 113)⟩,⟨⟨Z192,(R (R Z4512 u63 63) u127 127),Z192,Z192⟩,⟨(R Z1248 u87 87),(R Z5503 u22 22),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2204,Z6794,Z2204,Z2204⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z496 78),(R (R (R (R Z4812 u8 8) u22 22) u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1442 90),(R (R Z5788 u63 63) u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2323 109),(R (R Z7378 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4946,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6220,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z7833,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,(R (R (R Z5326 u22 22) u63 63) u127 127),Z1125,Z1125⟩,⟨Z2032,(R Z6536 u94 94),Z2032,Z2032⟩,Z2776⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4706 u63 63) u127 127),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1336 90),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2232 107),(R Z7172 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,(R (R Z5837 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7451,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3309⟩,⟨⟨(R u90 Z926 90),Z4996,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1731,(R (R Z6280 u16 16) u80 80),Z1731,Z1731⟩,(R u113 Z2558 113),Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1156,(R (R Z5396 u63 63) u127 127),Z1156,Z1156⟩,⟨Z2080,Z6620,Z2080,Z2080⟩,Z2841⟩,⟨⟨Z341,(R Z4747 u8 8),Z341,Z341⟩,⟨Z1365,Z5687,Z1365,Z1365⟩,⟨(R u43 Z2248 43),(R (R Z7330 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3052⟩,⟨⟨(R Z591 u16 16),(R Z4873 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1517 u94 94),Z5980,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2457 u16 16),Z7646,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3326⟩,⟨⟨Z986,Z5032,Z986,Z986⟩,⟨Z1807,Z6352,Z1807,Z1807⟩,Z2642,Z3639⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4119 u63 63) u127 127),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1210,(R Z5460 u22 22),Z1210,Z1210⟩,⟨Z2100,Z6696,Z2100,Z2100⟩,Z2875⟩,⟨⟨Z406,(R (R Z4785 u8 8) u87 87),Z406,Z406⟩,⟨Z1411,(R (R Z5731 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2299 45),(R (R Z7358 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3101⟩,⟨⟨(R u109 Z659 109),(R Z4895 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1589,Z6128,Z1589,Z1589⟩,⟨(R u113 Z2507 113),Z7750,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3439⟩,⟨⟨Z1003,Z5199,Z1003,Z1003⟩,⟨Z1879,Z6412,Z1879,Z1879⟩,Z2673,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1063 u22 22),(R (R Z5276 u63 63) u127 127),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z1968 u6 6),Z6478,(R Z1968 u6 6),(R Z1968 u6 6)⟩,Z2742⟩,⟨⟨(R u1 Z207 1),Z4539,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,(R Z5522 u87 87),Z1254,Z1254⟩,⟨(R u43 Z2213 43),Z6824,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2957⟩,⟨⟨(R u90 Z501 90),(R (R Z4820 u8 8) u87 87),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1446,(R (R Z5806 u63 63) u127 127),Z1446,Z1446⟩,⟨(R u109 Z2327 109),(R (R Z7383 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4955 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1660,(R (R Z6242 u16 16) u80 80),Z1660,Z1660⟩,⟨(R u49 Z2529 49),Z7844,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1133 70),(R (R Z5362 u63 63) u127 127),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2048,Z6564,Z2048,Z2048⟩,Z2784⟩,⟨⟨(R u70 Z289 70),(R (R Z4718 u63 63) u127 127),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u90 Z1343 90),Z5655,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2236 107),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2993⟩,⟨⟨(R u107 Z554 107),(R Z4855 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1472,(R (R Z5859 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u109 Z2363 109),Z7507,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3313 u127 127)⟩,⟨⟨Z941,Z5004,Z941,Z941⟩,⟨Z1754,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1754,Z1754⟩,(R u49 Z2579 49),Z3585⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3976 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R (R Z5407 u63 63) u127 127),Z1160,Z1160⟩,⟨Z2084,Z6648,Z2084,Z2084⟩,Z2853⟩,⟨⟨(R Z349 u87 87),(R Z4768 u8 8),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1384,(R (R Z5701 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u43 Z2252 43),(R (R Z7338 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z614 u80 80),(R Z4878 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z6000,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨Z2482,Z7673,Z2482,Z2482⟩,Z3337⟩,⟨⟨Z991,Z5043,Z991,Z991⟩,⟨Z1841,Z6364,Z1841,Z1841⟩,Z2648,Z3656⟩⟩,⟨⟨⟨Z176,Z4265,Z176,Z176⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5477 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2881⟩,⟨⟨Z455,(R Z4792 u8 8),Z455,Z455⟩,⟨Z1419,Z5739,Z1419,Z1419⟩,⟨(R u45 Z2308 45),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3105⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4899 u8 8),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1610,Z6144,Z1610,Z1610⟩,⟨(R u113 Z2511 113),Z7759,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3464⟩,⟨⟨Z1007,(R Z5214 u22 22),Z1007,Z1007⟩,⟨Z1885,Z6428,Z1885,Z1885⟩,Z2677,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,Z5292,Z1077,Z1077⟩,⟨(R u70 Z1985 70),Z6488,(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R Z2756 u22 22)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4582,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1279 u26 26),(R Z5538 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2223 43),Z6864,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2973⟩,⟨⟨(R u90 Z505 90),(R Z4838 u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1450 90),(R (R Z5816 u63 63) u127 127),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2331 45),(R (R Z7393 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3301⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4968 u87 87),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z6254 u16 16) u80 80),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R u113 Z2549 113),Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u94 94),Z5368,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2052,(R Z6584 u94 94),Z2052,Z2052⟩,Z2810⟩,⟨⟨Z300,(R (R Z4732 u63 63) u127 127),Z300,Z300⟩,⟨(R u90 Z1353 90),(R (R Z5662 u63 63) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2240 107),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z565,(R Z4860 u8 8),Z565,Z565⟩,⟨Z1489,(R (R Z5867 u63 63) u127 127),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7552,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3317⟩,⟨⟨Z960,(R (R Z5011 u63 63) u127 127),Z960,Z960⟩,⟨Z1778,Z6308,Z1778,Z1778⟩,(R u113 Z2603 113),Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4033 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1164,(R (R Z5417 u63 63) u127 127),Z1164,Z1164⟩,⟨Z2090,Z6674,Z2090,Z2090⟩,(R Z2865 u64 64)⟩,⟨⟨(R u70 Z380 70),(R Z4775 u8 8),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1393,(R (R Z5707 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u107 Z2272 107),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3083⟩,⟨⟨Z618,(R (R (R Z4882 u8 8) u63 63) u127 127),Z618,Z618⟩,⟨Z1574,Z6020,Z1574,Z1574⟩,⟨(R Z2486 u80 80),(R Z7686 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3385⟩,⟨⟨Z995,Z5049,Z995,Z995⟩,⟨Z1853,Z6378,Z1853,Z1853⟩,Z2663,Z3675⟩⟩,⟨⟨⟨Z182,(R Z4356 u22 22),Z182,Z182⟩,⟨Z1240,(R Z5483 u22 22),Z1240,Z1240⟩,⟨Z2155,(R (R Z6771 u16 16) u80 80),Z2155,Z2155⟩,Z2885⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4796 u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1423,(R (R Z5749 u63 63) u127 127),Z1423,Z1423⟩,⟨(R u45 Z2312 45),(R (R Z7370 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4903 u8 8) u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6160,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2515 113),(R Z7787 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩,⟨⟨Z1021,Z5247,Z1021,Z1021⟩,⟨Z1889,Z6444,Z1889,Z1889⟩,(R u49 Z2682 49),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R (R Z5309 u63 63) u127 127),Z1093,Z1093⟩,⟨Z2018,Z6508,Z2018,Z2018⟩,Z2771⟩,⟨⟨(R u65 Z233 65),(R (R Z4648 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1286 90),(R (R (R Z5565 u63 63) u87 87) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2227 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2983⟩,⟨⟨(R u43 Z525 43),(R Z4844 u8 8),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1454 90),(R (R Z5831 u63 63) u127 127),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2337 45),Z7399,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3305⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4991,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6264 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2553 113),Z3559⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1152,Z5385,Z1152,Z1152⟩,⟨Z2060,Z6604,Z2060,Z2060⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R Z323 u8 8),(R Z4740 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5679 u63 63) u127 127),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2244 43),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z587 u16 16),(R Z4869 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1513 u94 94),Z5964,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7593,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3322⟩,⟨⟨Z982,Z5027,Z982,Z982⟩,⟨Z1782,Z6332,Z1782,Z1782⟩,(R u113 Z2617 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4048 u8 8) u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,(R Z5450 u22 22),Z1168,Z1168⟩,⟨Z2095,Z6684,Z2095,Z2095⟩,Z2870⟩,⟨⟨(R u70 Z391 70),(R Z4780 u8 8),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1407,(R (R Z5724 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u107 Z2276 107),(R (R Z7354 u16 16) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3096⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1580,Z6112,Z1580,Z1580⟩,⟨(R u49 Z2495 49),Z7723,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3432⟩,⟨⟨Z999,Z5054,Z999,Z999⟩,⟨Z1862,Z6392,Z1862,Z1862⟩,Z2669,Z3684⟩⟩,⟨⟨⟨Z187,Z4486,Z187,Z187⟩,⟨Z1244,(R Z5494 u22 22),Z1244,Z1244⟩,⟨Z2178,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2178,Z2178⟩,Z2893⟩,⟨⟨(R u78 Z486 78),(R (R Z4802 u8 8) u22 22),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1433,(R (R Z5773 u63 63) u127 127),Z1433,Z1433⟩,⟨(R u109 Z2317 109),(R (R Z7374 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3158⟩,⟨⟨(R Z773 u80 80),Z4935,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1627,Z6188,Z1627,Z1627⟩,⟨(R u113 Z2519 113),Z7808,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩,⟨⟨Z1031,Z5256,Z1031,Z1031⟩,⟨Z1944,Z6454,Z1944,Z1944⟩,(R u113 Z2708 113),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1039,Z5271,Z1039,Z1039⟩,⟨(R Z1965 u6 6),Z6468,(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u113 Z2726 113)⟩,⟨⟨Z193,Z4514,Z193,Z193⟩,⟨(R Z1249 u87 87),(R (R (R Z5505 u22 22) u63 63) u127 127),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2205,Z6796,Z2205,Z2205⟩,Z2942⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4814 u8 8) u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1443 90),Z5789,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2324 109),(R (R Z7379 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3186⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4948,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6232 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z7834,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1127 70),(R (R (R Z5339 u63 63) u87 87) u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2035,Z6540,Z2035,Z2035⟩,Z2778⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z4708 u63 63) u127 127),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u90 Z1337 90),(R (R (R Z5586 u63 63) u87 87) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2233 107),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u107 Z547 107),(R Z4851 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1467,Z5853,Z1467,Z1467⟩,⟨(R u109 Z2360 109),(R Z7478 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3310⟩,⟨⟨(R u90 Z927 90),Z4997,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1742,(R (R Z6284 u16 16) u80 80),Z1742,Z1742⟩,Z2575,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1157,Z5398,Z1157,Z1157⟩,⟨Z2081,Z6624,Z2081,Z2081⟩,Z2844⟩,⟨⟨Z344,(R Z4748 u8 8),Z344,Z344⟩,⟨Z1381,Z5693,Z1381,Z1381⟩,⟨(R u43 Z2249 43),(R (R Z7333 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3054⟩,⟨⟨Z599,(R Z4874 u8 8),Z599,Z599⟩,⟨Z1523,Z5984,Z1523,Z1523⟩,⟨(R (R Z2458 u16 16) u64 64),Z7647,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3327⟩,⟨⟨(R Z988 u87 87),Z5034,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),Z6354,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2645,Z3651⟩⟩,⟨⟨⟨Z172,(R Z4194 u22 22),Z172,Z172⟩,⟨Z1219,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1219,Z1219⟩,⟨Z2101,(R Z6700 u64 64),Z2101,Z2101⟩,Z2877⟩,⟨⟨(R u1 Z414 1),(R Z4787 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z5736,Z1412,Z1412⟩,⟨(R u45 Z2300 45),(R (R Z7359 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3102⟩,⟨⟨(R u109 Z660 109),(R Z4896 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1599,Z6132,Z1599,Z1599⟩,⟨(R u113 Z2508 113),Z7752,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩,⟨⟨Z1004,(R (R Z5207 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1880,(R Z6416 u94 94),Z1880,Z1880⟩,Z2674,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1064 u22 22),Z5283,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R Z1969 u6 6),Z6480,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2745⟩,⟨⟨(R u1 Z211 1),(R (R Z4550 u63 63) u127 127),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1275 u26 26),(R Z5527 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2214 43),Z6843,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2958⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4822 u8 8) u87 87),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1447,Z5807,Z1447,Z1447⟩,⟨(R u109 Z2328 109),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4958 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1669,(R (R Z6244 u16 16) u80 80),Z1669,Z1669⟩,⟨(R u49 Z2530 49),(R Z7845 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1134,Z5364,Z1134,Z1134⟩,⟨Z2049,(R Z6568 u64 64),Z2049,Z2049⟩,Z2786⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4719 u63 63) u127 127),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1347 90),Z5657,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2237 107),Z7253,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2999⟩,⟨⟨(R u107 Z556 107),(R Z4856 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1473,Z5860,Z1473,Z1473⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7511 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3314 u127 127)⟩,⟨⟨Z957,Z5006,Z957,Z957⟩,⟨Z1755,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1755,Z1755⟩,(R u49 Z2588 49),Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3982 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1161,(R (R Z5411 u63 63) u127 127),Z1161,Z1161⟩,⟨Z2085,Z6660,Z2085,Z2085⟩,Z2856⟩,⟨⟨(R Z350 u87 87),(R Z4772 u8 8),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1385,Z5703,Z1385,Z1385⟩,⟨(R u107 Z2269 107),(R (R Z7341 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z615,(R Z4879 u8 8),Z615,Z615⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6008,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R Z2483 u80 80),Z7674,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3339⟩,⟨⟨Z992,Z5044,Z992,Z992⟩,⟨Z1843,(R Z6368 u94 94),Z1843,Z1843⟩,Z2650,Z3671⟩⟩,⟨⟨⟨Z177,Z4294,Z177,Z177⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5478 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6767 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2882⟩,⟨⟨Z459,(R Z4793 u8 8),Z459,Z459⟩,⟨Z1420,(R (R Z5742 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u45 Z2309 45),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z4900 u8 8) u63 63) u127 127),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6148,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2512 113),(R Z7762 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩,⟨⟨Z1008,(R (R (R Z5221 u22 22) u63 63) u127 127),Z1008,Z1008⟩,⟨Z1886,Z6432,Z1886,Z1886⟩,Z2678,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1089 u87 87),Z5299,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u70 Z1988 70),(R Z6492 u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R Z2757 u22 22)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4606,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1281 90),(R Z5540 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2224 43),(R Z6868 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2976 90)⟩,⟨⟨Z512,(R Z4840 u8 8),Z512,Z512⟩,⟨(R u90 Z1451 90),Z5823,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2332 45),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3302⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4970 u87 87),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z6256 u16 16) u80 80),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u113 Z2550 113),Z3553⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3863,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1149,Z5369,Z1149,Z1149⟩,⟨Z2054,(R Z6588 u94 94),Z2054,Z2054⟩,(R Z2811 u63 63)⟩,⟨⟨Z317,(R Z4734 u8 8),Z317,Z317⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5671 u63 63) u127 127),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2241 107),(R (R Z7302 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3015 43)⟩,⟨⟨Z567,(R Z4865 u8 8),Z567,Z567⟩,⟨Z1490,(R (R Z5868 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7556 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3318⟩,⟨⟨Z962,Z5022,Z962,Z962⟩,⟨Z1779,Z6312,Z1779,Z1779⟩,(R u113 Z2605 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4045 u8 8) u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,(R (R Z5420 u22 22) u87 87),Z1165,Z1165⟩,⟨Z2092,Z6676,Z2092,Z2092⟩,(R Z2866 u64 64)⟩,⟨⟨(R u70 Z382 70),(R Z4776 u8 8),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1397,(R (R Z5716 u63 63) u127 127),Z1397,Z1397⟩,⟨(R u107 Z2273 107),(R (R Z7348 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3089⟩,⟨⟨(R u45 Z631 45),(R Z4884 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1575,Z6024,Z1575,Z1575⟩,⟨(R u49 Z2490 49),Z7693,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3412⟩,⟨⟨Z996,(R (R Z5050 u63 63) u127 127),Z996,Z996⟩,⟨Z1856,Z6380,Z1856,Z1856⟩,Z2664,Z3677⟩⟩,⟨⟨⟨Z184,(R (R (R Z4366 u22 22) u63 63) u127 127),Z184,Z184⟩,⟨Z1241,(R Z5484 u22 22),Z1241,Z1241⟩,⟨Z2175,(R (R Z6773 u16 16) u80 80),Z2175,Z2175⟩,Z2886⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4797 u8 8),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1430,(R (R Z5752 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u109 Z2313 109),(R (R Z7371 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z748 u16 16),(R Z4922 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6168 u64 64),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2516 113),(R (R Z7790 u64 64) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩,⟨⟨Z1022,Z5248,Z1022,Z1022⟩,⟨(R u45 Z1892 45),(R Z6448 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2687 49),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1094 u87 87),(R (R Z5311 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2020,Z6516,Z2020,Z2020⟩,Z2773⟩,⟨⟨(R u65 Z239 65),(R (R Z4692 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1287 90),(R Z5572 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2228 107),Z7092,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2984⟩,⟨⟨(R u43 Z530 43),(R Z4845 u8 8),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1455 90),Z5833,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2356 109),Z7406,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3306⟩,⟨⟨(R u90 Z920 90),Z4993,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6272 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2554 113),Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1153,(R (R Z5389 u63 63) u127 127),Z1153,Z1153⟩,⟨Z2061,Z6608,Z2061,Z2061⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨Z328,(R Z4743 u8 8),Z328,Z328⟩,⟨(R (R u90 Z1359 90) u94 94),Z5681,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z7312 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z588 u16 16),(R Z4870 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1514 u94 94),(R (R Z5968 u16 16) u80 80),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7601 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3323⟩,⟨⟨(R Z983 u87 87),(R (R Z5028 u63 63) u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1784,Z6336,Z1784,Z1784⟩,Z2626,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1201,Z1201⟩,⟨Z2096,(R Z6688 u64 64),Z2096,Z2096⟩,Z2871⟩,⟨⟨(R u70 Z392 70),(R Z4781 u8 8),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1408,Z5726,Z1408,Z1408⟩,⟨(R u107 Z2277 107),(R (R Z7355 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3098⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4889 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1583,Z6116,Z1583,Z1583⟩,⟨(R u49 Z2499 49),(R Z7737 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3433⟩,⟨⟨Z1000,(R (R Z5055 u63 63) u127 127),Z1000,Z1000⟩,⟨Z1864,Z6396,Z1864,Z1864⟩,Z2670,Z3686⟩⟩,⟨⟨⟨Z188,Z4498,Z188,Z188⟩,⟨Z1245,(R Z5495 u22 22),Z1245,Z1245⟩,⟨Z2201,Z6779,Z2201,Z2201⟩,(R u49 Z2902 49)⟩,⟨⟨(R u90 Z488 90),(R (R Z4806 u8 8) u22 22),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1434 u26 26),(R (R Z5778 u63 63) u127 127),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2320 109),(R (R Z7375 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3176⟩,⟨⟨(R Z774 u80 80),(R (R Z4936 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1630,Z6204,Z1630,Z1630⟩,⟨(R u113 Z2521 113),Z7813,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩,⟨⟨Z1033,(R (R Z5257 u63 63) u127 127),Z1033,Z1033⟩,⟨Z1946,Z6456,Z1946,Z1946⟩,(R u113 Z2713 113),Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23089 ok23089)
