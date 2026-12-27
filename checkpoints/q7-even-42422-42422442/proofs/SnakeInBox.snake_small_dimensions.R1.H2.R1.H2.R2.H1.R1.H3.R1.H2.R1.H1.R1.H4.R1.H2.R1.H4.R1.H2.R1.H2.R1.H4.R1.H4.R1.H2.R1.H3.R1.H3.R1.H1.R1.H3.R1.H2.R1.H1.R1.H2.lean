import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s15072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9002947946860493013028) (lf 57349) (lf 57349)) (lf 1035941177416278150) (lf 8523735119) (lf 3383707)) (node (node (lf 13758472331) (lf 1153055653616320568) (lf 13758472331) (lf 13758472331)) (lf 1712209) (lf 139104664461493) (lf 950373879711924232)) (node (lf 57727112241161) (lf 1810635) (lf 9445872513900345000124) (lf 7674647250169005228040)) (node (lf 64324987297813) (lf 1908841) (lf 3162407) (lf 9002812830075578630164))) (node (node (node (lf 4630618117) (lf 8781496947082539794470) (lf 4630618117) (lf 4630618117)) (lf 119310502109321) (lf 70926084202601) (lf 2080894)) (node (node (lf 1243022085866012676) (lf 8781713131959281877052) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 114912791199944) (lf 17114783927) (lf 950362886877184042)) (node (lf 1400997) (lf 16980353237) (lf 1153061708850118846) (lf 9002947931467330224136)) (node (lf 135252212596902) (lf 132506789388489) (lf 3457359) (lf 9445795896623801139220))) (node (node (node (lf 9597689991) (lf 8707800044979138199594) (lf 9597689991) (lf 9597689991)) (lf 1679437) (lf 17248952553) (lf 138549740404776)) (node (lf 12819062927) (lf 134704470204565) (lf 141303956185305) (lf 129756532932664)) (node (lf 1974441) (lf 7047258181) (lf 8658034801) (lf 6936714440123032567822)) (node (lf 8389107765) (lf 16040960235) (lf 3309923) (lf 8707628904894762926116))) (node (node (node (lf 1006739467) (lf 9445795913116475555890) (lf 1006739467) (lf 1006739467)) (lf 8707854109071898132620) (lf 112434676557187077582389300) (lf 139651667968076)) (node (lf 10847144912192706764806) (lf 729173) (lf 70926889558125) (lf 8781316786604770230280)) (node (lf 64325255864371) (lf 1892455) (lf 3211529) (lf 6936714443421567451156)) (node (lf 125908377215173) (lf 16175177963) (lf 3277173) (lf 936838887815708708)))) (node (node (node (node (lf 1138821) (lf 8781713118765142343716) (lf 1138821) (lf 1138821)) (lf 57729259970569) (lf 140203907735783) (lf 3506559)) (node (node (lf 1216014781350232070) (lf 7674728343549600366652) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 5436465225) (lf 9150688575524852891828) (lf 950362884863918092)) (node (lf 57728185999369) (lf 2056403) (lf 2089087) (lf 1152996279987929096)) (node (lf 134702322573477) (lf 108807751488355205487820872) (lf 3350935) (lf 936830091722686484))) (node (node (node (lf 10000343173) (lf 801734195918815274) (lf 10000343173) (lf 10000343173)) (lf 128107132035209) (lf 70926084153425) (lf 112163608428616)) (node (node (lf 12147925125) (lf 1098992671039324240) (lf 12147925125) (lf 12147925125)) (lf 1728595) (lf 70926621122665) (lf 1044951123436044330)) (node (lf 1548453) (lf 843877) (lf 8658083965) (lf 801717703244398604)) (node (lf 3825655849) (lf 136905372803273) (lf 3424599) (lf 747687701855387684))) (node (node (node (lf 13355835527) (lf 9445795908718429044778) (lf 13355835527) (lf 13355835527)) (lf 59928820162573) (lf 1990771) (lf 136351522422836)) (node (lf 12751945870) (lf 9002984002601856041108) (lf 1121531563521933528) (lf 1062965523153518652)) (node (lf 100617462112403) (lf 7315693605) (lf 141304359002353) (lf 9445480641351349747726)) (node (lf 17047216310) (lf 16040943787) (lf 3342697) (lf 801730897383931940))) (node (node (node (lf 10403045515) (lf 1062952873400696888) (lf 10403045515) (lf 10403045515)) (lf 12322920481182758551622) (lf 139104933028083) (lf 139654620758136)) (node (lf 127005875298439) (lf 8120901705) (lf 114852675792889672121417788) (lf 738665109437841416)) (node (lf 29140480991253) (lf 7986798631) (lf 3178765) (lf 6272640663966070390804)) (node (lf 954875284611965060) (lf 132507057823949) (lf 3424633) (lf 1153011673150717988)))) (node (node (node (node (lf 1204363) (lf 846767993437749286) (lf 1204363) (lf 1204363)) (lf 128106595147973) (lf 1080995317913796814) (lf 1490998)) (node (node (lf 3422724115) (lf 9445615774628938547260) (lf 3422724115) (lf 3422724115)) (lf 62127843418185) (lf 8523800631) (lf 950357388916310052)) (node (lf 15637749927) (lf 2056347) (lf 1720445434923499630) (lf 8707709954294892953608)) (node (lf 846776247694688404) (lf 108807751488355205487591464) (lf 3522881) (lf 8781532965983954173972))) (node (node (node (lf 13221601413) (lf 1098971775351849002) (lf 13221601413) (lf 13221601413)) (lf 8560262138234951729288) (lf 16175194349) (lf 131955086458956)) (node (node (lf 14563844233) (lf 9445795929609149972560) (lf 14563844233) (lf 14563844233)) (lf 1728659) (lf 70926621024313) (lf 1153037514493132842)) (node (lf 1941693) (lf 1925349) (lf 8658083961) (lf 7231970430594467725324)) (node (lf 8120639541) (lf 9150666052579048063144) (lf 3375457) (lf 8781397866791225835556))) (node (node (node (lf 9740205152082650513412) (lf 1071954575231483954) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 121510062301381) (lf 16846315699) (lf 131953610063926)) (node (lf 1315106069458231300) (lf 12618104419557378146326) (lf 1024123) (lf 1153055659186454644)) (node (lf 133053122248883) (lf 15638241477) (lf 141304291885296) (lf 855787292823355406)) (node (lf 175930450870328) (lf 110016824881924623630630988) (lf 3309933) (lf 7674647265562168016932))) (node (node (node (lf 7453250302387237781643) (lf 107764890763320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131405666967751) (lf 139104664576181) (lf 9298276004821570879540)) (node (lf 1035927981128999046) (lf 16711885001) (lf 141304224719085) (lf 9445471630853560107016)) (node (lf 33538930286613) (lf 15638257863) (lf 3326221) (lf 7231889370199221420052)) (node (lf 1630279) (lf 16175177933) (lf 3187075) (lf 8707709969688055742500)))) (node (node (node (node (lf 2483101701) (lf 7231970444888118886438) (lf 2483101701) (lf 2483101701)) (lf 128106595147913) (lf 1974385) (lf 1736788)) (node (node (lf 12013707411) (lf 9445669817824467091516) (lf 12013707411) (lf 12013707411)) (lf 132505178595533) (lf 16712130743) (lf 950352991003951142)) (node (lf 128104447385737) (lf 1024093) (lf 140204578824383) (lf 7674728314962298044424)) (node (lf 31339772796967) (lf 136904835915977) (lf 3293509) (lf 9445669795834234535956))) (node (node (node (lf 1105927) (lf 8707709972986590625834) (lf 1105927) (lf 1105927)) (lf 13893214411) (lf 17248952559) (lf 139654083887216)) (node (lf 14496727176) (lf 102762974726248130400632900) (lf 136905775554793) (lf 1062965522482430002)) (node (lf 2886000655) (lf 1990891) (lf 8658067577) (lf 9445579719443640451084)) (node (lf 1414197357230506010) (lf 9150666052578913616040) (lf 3490145) (lf 6936741473815424745508))) (node (node (node (lf 11342520453) (lf 9002857882564526833714) (lf 11342520453) (lf 11342520453)) (lf 130305886822541) (lf 68727597867093) (lf 116561655005256)) (node (lf 12148056197) (lf 1728711) (lf 16980599019) (lf 7674485120582419595272)) (node (lf 1482805) (lf 16443547845) (lf 3219847) (lf 9445579720543152078862)) (node (lf 11953940565911115702276) (lf 13429788191944845590604) (lf 3457393) (lf 9002812838871671652388))) (node (node (node (lf 1207006482449645572) (lf 1153029265336860728) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 131405532684431) (lf 136905641205973) (lf 9372081028500401651824)) (node (lf 22542605918217) (lf 761883) (lf 139104664527037) (lf 8560036922513145774088)) (node (lf 64325255864341) (lf 16040911015) (lf 3227941) (lf 8781415872393642328084)) (node (lf 13490512007) (lf 1957999) (lf 3441021) (lf 936853187104210980))))) (node (node (node (node (node (lf 90117) (lf 9445669804630327558180) (lf 90117) (lf 90117)) (lf 1646665) (lf 110621361578709332567834702) (lf 3408255)) (node (node (lf 13758472325) (lf 1044939579771912252) (lf 13758472325) (lf 13758472325)) (lf 44535523156041) (lf 139104664330421) (lf 1153037512211431432)) (node (lf 31338833158153) (lf 2056413) (lf 9445872513899808129212) (lf 846751500763332616)) (node (lf 103915996995733) (lf 66528037642313) (lf 3162419) (lf 9445534687845413175316))) (node (node (node (lf 2483200005) (lf 9445579733737291612198) (lf 2483200005) (lf 2483200005)) (lf 128106595131529) (lf 70926084186217) (lf 136350717116456)) (node (node (lf 1243039680132456452) (lf 9445795918614033694780) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 131955422773452) (lf 16577781943) (lf 116011228807210)) (node (lf 1548459) (lf 16980353229) (lf 1148555360443678910) (lf 6567779557548658819084)) (node (lf 135252682399910) (lf 136904835899593) (lf 3391829) (lf 9445804903823055896596))) (node (node (node (lf 11208302727) (lf 8781587021274110623786) (lf 11208302727) (lf 11208302727)) (lf 42336231399437) (lf 16175145169) (lf 139649252048936)) (node (lf 1261710) (lf 9003002018649834406084) (lf 9445854497302812360920) (lf 134154579509304)) (node (lf 1966248) (lf 7047258149) (lf 1056889) (lf 8781388847497343172622)) (node (lf 16980091061) (lf 15906726059) (lf 3211625) (lf 8781415881189735350308))) (node (node (node (lf 2885787659) (lf 9445831941913494585394) (lf 2885787659) (lf 2885787659)) (lf 8707854107422429315212) (lf 112434528969722038816768052) (lf 131955623329876)) (node (lf 100616656707719) (lf 8120901717) (lf 70926889492541) (lf 6125057697579801018376)) (node (lf 33538661834789) (lf 7449944167) (lf 3227913) (lf 7674584206371291693076)) (node (lf 125908377247941) (lf 139104127639757) (lf 3252619) (lf 1044925280483213348)))) (node (node (node (node (lf 1204357) (lf 9445804912619148918820) (lf 1204357) (lf 1204357)) (lf 57729796874249) (lf 132507192058063) (lf 3539327)) (node (node (lf 13892706443) (lf 8560172059089269456956) (lf 13892706443) (lf 13892706443)) (lf 62127843434569) (lf 9298262528114529304756) (lf 950362884998135822)) (node (lf 11342766245) (lf 1728667) (lf 14093889002893577470062) (lf 7231970428395444469768)) (node (lf 134702322573461) (lf 108807751488355205487820840) (lf 3375425) (lf 1098959680723943444))) (node (node (node (lf 11074084997) (lf 9002812842170206535722) (lf 11074084997) (lf 11074084997)) (lf 8560262142083443769540) (lf 13577380161132323209296) (lf 113263120072776)) (node (node (lf 14295408773) (lf 9445777908613570691140) (lf 14295408773) (lf 14295408773)) (lf 696403) (lf 70926621122617) (lf 1062965521945559082)) (node (lf 1351821) (lf 876645) (lf 8658083965) (lf 9002812825677532119052)) (node (lf 8120639543) (lf 136905372803241) (lf 3490135) (lf 6936723459416915230756))) (node (node (node (lf 13356032135) (lf 9445804915917683802154) (lf 13356032135) (lf 13356032135)) (lf 51132458639373) (lf 7852679219) (lf 109963377180726)) (node (lf 1351717) (lf 729159) (lf 1153058410315186392) (lf 1153037515701092412)) (node (lf 133602945179827) (lf 6778560549) (lf 141304358969585) (lf 6936741461720796839950)) (node (lf 499769) (lf 16846250155) (lf 3178861) (lf 6936777502612443775012))) (node (node (node (lf 11476787339) (lf 1071960072789655608) (lf 11476787339) (lf 11476787339)) (lf 12322920481182758551566) (lf 136905641320661) (lf 139654889193596)) (node (lf 100066833784966) (lf 14564368585) (lf 141304224768245) (lf 6936714436824497684488)) (node (lf 64324987412517) (lf 6912794663) (lf 3195149) (lf 7674593213570546450452)) (node (lf 1026932878649892996) (lf 16175177957) (lf 3449251) (lf 7231970443788607258660)))) (node (node (node (node (lf 80273610948740) (lf 1044926379994841126) (lf 80273610948740) (lf 80273610948740)) (lf 110514274869385) (lf 1144046262788374734) (lf 1638472)) (node (node (lf 3422740499) (lf 8560226102284798001212) (lf 3422740499) (lf 3422740499)) (lf 7583965261) (lf 16712130803) (lf 116009483042852)) (node (lf 128104447402121) (lf 1126020867216195738) (lf 141304358985919) (lf 8781496930589865377800)) (node (lf 1098981675319574692) (lf 108807751488355205353373736) (lf 3547567) (lf 9445615752638705991700))) (node (node (node (lf 11074183301) (lf 855787294702403626) (lf 11074183301) (lf 11074183301)) (lf 8560262142083443769480) (lf 132507192074449) (lf 131955220676686)) (node (node (lf 1212552) (lf 9445804952201567518828) (lf 1212552) (lf 1212552)) (lf 1744981) (lf 113643749955258445950812216) (lf 116010422566962)) (node (lf 1941645) (lf 1990885) (lf 8658083953) (lf 7674692288364302270476)) (node (lf 8120639529) (lf 8855486620552901755048) (lf 3408225) (lf 9445480653445977653284))) (node (node (node (lf 9740205152082650513412) (lf 1098976173398360114) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 130306155323589) (lf 9224480056519836713138) (lf 136351656640566)) (node (lf 10773348927599102173188) (lf 1777875) (lf 1040507) (lf 6936606350433440595976)) (node (lf 1089971177462849682) (lf 15638241445) (lf 141304291852528) (lf 8560136005003482988558)) (node (lf 1613893) (lf 13429788193594314408036) (lf 3342701) (lf 8560090981101837107236))) (node (node (node (lf 1155085) (lf 129755123646520) (lf 1155085) (lf 1155085)) (lf 131405666967695) (lf 139104933028069) (lf 9298077857433082495048)) (node (lf 126456052375686) (lf 1777865) (lf 141304224719037) (lf 747672308692598792)) (node (lf 64325524332597) (lf 15638257831) (lf 3162383) (lf 7674611227969055965204)) (node (lf 5302198343) (lf 139104127590605) (lf 3219847) (lf 8781496945983028166692)))) (node (node (node (node (lf 4630585349) (lf 7674692302657953431590) (lf 4630585349) (lf 4630585349)) (lf 128107132035269) (lf 62129856946281) (lf 1966192)) (node (node (lf 12013756563) (lf 8707908141265799938108) (lf 12013756563) (lf 12013756563)) (lf 132505178595529) (lf 17114783987) (lf 950362886608748582)) (node (lf 15637749897) (lf 8389369941) (lf 140204310388927) (lf 8560226073697495678984)) (node (lf 105015642841255) (lf 136904835915945) (lf 3342661) (lf 8781695095570539806740))) (node (node (node (lf 1006706695) (lf 8781496949281563050026) (lf 1006706695) (lf 1006706695)) (lf 15772262603) (lf 16175194321) (lf 138555109113976)) (node (lf 1769608) (lf 102762089264516544363790356) (lf 141303956300009) (lf 1098994319501459506)) (node (lf 7449436199) (lf 133056612319460) (lf 8658067577) (lf 6125057700878335901710)) (node (lf 1548349) (lf 7449976939) (lf 3514795) (lf 7231889378995314442276))) (node (node (node (lf 13490266249) (lf 9445579740334361378866) (lf 13490266249) (lf 13490266249)) (lf 8707854109071898132676) (lf 68727597867061) (lf 116561923440716)) (node (lf 1026919682362613892) (lf 2023635) (lf 17114816755) (lf 6272559592575707807752)) (node (lf 33538930286643) (lf 16443547813) (lf 3252619) (lf 9445795893325266255886)) (node (lf 117111747322053) (lf 13429788193594314358860) (lf 3482023) (lf 9445534696641506197540))) (node (node (node (lf 147339658502154) (lf 1098992666072973368) (lf 147339658502154) (lf 147339658502154)) (lf 1071971074416656582) (lf 136905641205941) (lf 9372081032898448162936)) (node (lf 57727112241189) (lf 1007691) (lf 139104664395965) (lf 9445480638052814864392)) (node (lf 33538661720085) (lf 16577781927) (lf 3260709) (lf 9445498659048394145812)) (node (lf 15503843527) (lf 69826572574799) (lf 3506557) (lf 1098982773689843748))))) (node (node (node (node (node (lf 155655) (lf 8781695104366632828964) (lf 155655) (lf 155655)) (lf 57729796874309) (lf 140203907735787) (lf 3441023)) (node (node (lf 112159649513604) (lf 1062953978281427004) (lf 112159649513604) (lf 112159649513604)) (lf 5436465229) (lf 9298276040563618513108) (lf 950352989259120652)) (node (lf 57728185999397) (lf 1810587) (lf 9335178535360133824700) (lf 936823494652919816)) (node (lf 134702859460787) (lf 66528037642281) (lf 3359035) (lf 846758097833099284))) (node (node (node (lf 4630814725) (lf 8707800042780114944038) (lf 4630814725) (lf 4630814725)) (lf 128107668971721) (lf 62129722695761) (lf 138549740404776)) (node (node (lf 12147925139) (lf 9445804925813288452156) (lf 12147925139) (lf 12147925139)) (lf 131955422773448) (lf 2039929) (lf 950367284923760682)) (node (lf 1400973) (lf 1056849) (lf 2105473) (lf 9002749775282748817420)) (node (lf 3825655861) (lf 136904835899561) (lf 3424597) (lf 6272640672762163413028))) (node (node (node (lf 13355786375) (lf 9445669807928862441514) (lf 13355786375) (lf 13355786375)) (lf 59928820162629) (lf 17248952529) (lf 100067638165556)) (node (lf 1556634) (lf 8117540287063797563540) (lf 1153058410315284712) (lf 140751649374264)) (node (lf 3691421747) (lf 7852630117) (lf 1056881) (lf 9445471634152094990350)) (node (lf 16912982196) (lf 16846282987) (lf 3228009) (lf 9002776810074652622884))) (node (node (node (lf 2885804043) (lf 936852081955274808) (lf 2885804043) (lf 2885804043)) (lf 8707854109071898083468) (lf 112434676543674628493180980) (lf 136353669906516)) (node (lf 127005875314855) (lf 729161) (lf 68727329366077) (lf 6272631650169745866760)) (node (lf 33538661834773) (lf 7047274535) (lf 3293449) (lf 9002749779680795328532)) (node (lf 117111747289221) (lf 16980484331) (lf 3375481) (lf 1071946878650089508)))) (node (node (node (node (lf 1138823) (lf 9445831934216913190948) (lf 1138823) (lf 1138823)) (lf 99135754527527676485877828) (lf 140203907735759) (lf 1376296)) (node (node (lf 13892706439) (lf 8707746011679214305340) (lf 13892706439) (lf 13892706439)) (lf 7583965263) (lf 8523817079) (lf 950352989795991572)) (node (lf 92919941079177) (lf 2056395) (lf 1720445434923532406) (lf 7674692286165279014920)) (node (lf 134702859460757) (lf 108807456308923179341512744) (lf 3440961) (lf 9002857866071852417044))) (node (node (node (lf 13221568645) (lf 846770192461004842) (lf 13221568645) (lf 13221568645)) (lf 7969930299079227113608) (lf 132507192107241) (lf 131954818023496)) (node (node (lf 14295670933) (lf 9445804930211334963268) (lf 14295670933) (lf 14295670933)) (lf 1745107) (lf 66528306077753) (lf 1071972721200316458)) (node (lf 1941669) (lf 1594336947366314084) (lf 70927023808625) (lf 104463000338444)) (node (lf 66524279136297) (lf 136904835670185) (lf 3440987) (lf 7674593222366639472676))) (node (node (node (lf 1122313) (lf 846774590507515954) (lf 1122313) (lf 1122313)) (lf 59928551661581) (lf 16846332147) (lf 112162400469046)) (node (lf 1315079681179164676) (lf 974937) (lf 1153058410180968664) (lf 1153049062116687976)) (node (lf 133602945163411) (lf 15906709733) (lf 141304224751857) (lf 846754799298215950)) (node (lf 1056829) (lf 9224444023324234301610) (lf 3195245) (lf 855781796741529636))) (node (node (node (lf 13624270987) (lf 1098981670956531768) (lf 13624270987) (lf 13624270987)) (lf 12322920481182758518798) (lf 136905641320629) (lf 9150404808059149271080)) (node (lf 126456052383911) (lf 16711885013) (lf 141304224768189) (lf 8560027915313891016712)) (node (lf 64324987412501) (lf 16040927463) (lf 3244301) (lf 8781397857995132813332)) (node (lf 1026937276696404100) (lf 139104396091597) (lf 3506553) (lf 7674692301558441803812)))) (node (node (node (node (lf 1089541) (lf 1153012772662345766) (lf 1089541) (lf 1089541)) (lf 128107132035271) (lf 1144046262788341966) (lf 1671244)) (node (node (lf 3422773267) (lf 8707800054874742849596) (lf 3422773267) (lf 3422773267)) (lf 7583965257) (lf 17114800375) (lf 950373881590972452)) (node (lf 11342749833) (lf 761941) (lf 141304358953151) (lf 9002857859474782650376)) (node (lf 1098981675319459988) (lf 136905372803303) (lf 3178821) (lf 8781587009179482718228))) (node (node (node (lf 13221666949) (lf 7674692304856976687146) (lf 13221666949) (lf 13221666949)) (lf 8560262142083443753096) (lf 16175194345) (lf 136355548954736)) (node (lf 14496727176) (lf 64327403610181) (lf 113643749955258445145505848) (lf 950367285460631602)) (node (lf 12684927117) (lf 1925351) (lf 8658083953) (lf 8560136003903971360780)) (node (lf 4094058539) (lf 9150634525732254580904) (lf 3440993) (lf 6567806592340562624548))) (node (node (node (lf 11342520455) (lf 1153019369732112434) (lf 11342520455) (lf 11342520455)) (lf 114912724033677) (lf 2007157) (lf 138550679928886)) (node (lf 1315106070263537668) (lf 1777863) (lf 17114833147) (lf 7674476113383164837896)) (node (lf 133052988022930) (lf 16443613413) (lf 141304157634800) (lf 8707709957593427836942)) (node (lf 46734412161093) (lf 13429734148749317144652) (lf 3162479) (lf 8707664933691781955620))) (node (node (node (lf 147335430619140) (lf 134153170223160) (lf 147335430619140) (lf 147335430619140)) (lf 113813078204559) (lf 139104933028053) (lf 9298276037806919712880)) (node (lf 1384489) (lf 2040025) (lf 141304224653501) (lf 6936723444023752441864)) (node (lf 31339638464533) (lf 16577847527) (lf 3277077) (lf 8560054943508725055508)) (node (lf 13893181639) (lf 16980484325) (lf 3391869) (lf 9002857874867945439268)))) (node (node (node (node (lf 1409392645) (lf 8560136018197622521894) (lf 1409392645) (lf 1409392645)) (lf 114912455598217) (lf 70926084202605) (lf 2031736)) (node (node (lf 945853788618653843) (lf 8781695117560772362300) (lf 945853788618653843) (lf 945853788618653843)) (lf 132505178579145) (lf 16577880247) (lf 950357389318963242)) (node (lf 1044928033423917192) (lf 8389369933) (lf 1153061709118619886) (lf 8707800026287440527368)) (node (lf 135802505322675) (lf 128108608430249) (lf 3424585) (lf 9445777882225291624468))) (node (node (node (lf 2617319431) (lf 9445579735936314867754) (lf 2617319431) (lf 2617319431)) (lf 13758980235) (lf 16175177961) (lf 131952670539816)) (node (lf 1269907) (lf 102762974726248130400632852) (lf 141303956283625) (lf 116012436029496)) (node (lf 7449436175) (lf 7315726437) (lf 1056893) (lf 6272631653468280750094)) (node (lf 499765) (lf 7315742763) (lf 3539297) (lf 7674611236765148987428))) (node (node (node (lf 900812293645844612) (lf 936853188043735090) (lf 900812293645844612) (lf 900812293645844612)) (lf 8117504253868195217548) (lf 66528305913909) (lf 131955086458956)) (node (lf 1368103) (lf 2023623) (lf 17114816747) (lf 6936642379230459625480)) (node (lf 31339638579237) (lf 15369543845) (lf 3318163) (lf 6567779561946705330196)) (node (lf 125907840344261) (lf 139104396091627) (lf 3195253) (lf 846766893926121508))) (node (node (node (lf 1207006482449645572) (lf 1153049056546455608) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 936862535504150670) (lf 136905641074869) (lf 950352988990685192)) (node (lf 31338833174537) (lf 12765696388744587329562) (lf 9445872513900345131228) (lf 6936741458422261956616)) (node (lf 64325524299813) (lf 15503777959) (lf 3309861) (lf 801722101290909716)) (node (lf 13893165191) (lf 8523751535) (lf 3539325) (lf 8781532974780047196196))))) (node (node (node (node (node (lf 1106053) (lf 9445777891021384646692) (lf 1106053) (lf 1106053)) (lf 44535120437257) (lf 132507192090831) (lf 3473791)) (node (node (lf 1171471) (lf 1153025970829000764) (lf 1171471) (lf 1171471)) (lf 62127843434573) (lf 9298276040563618513076) (lf 950357387305697292)) (node (lf 57727112224777) (lf 1728715) (lf 9445872510601273245884) (lf 1044909887320424456)) (node (lf 99517816152213) (lf 66527500509225) (lf 3506491) (lf 104463537209364))) (node (node (node (lf 9463472261) (lf 9445795906519405789222) (lf 9463472261) (lf 9463472261)) (lf 119311039013001) (lf 70926084186193) (lf 139649252048936)) (node (node (lf 14295408787) (lf 9445831947411052724284) (lf 14295408787) (lf 14295408787)) (lf 131955422757064) (lf 66528440393785) (lf 950373881993625642)) (node (lf 1941675) (lf 1585337443753328720) (lf 70927023841401) (lf 6936723446222775697420)) (node (lf 66524279136309) (lf 128108474212521) (lf 3490133) (lf 6567788577942053109796))) (node (node (node (lf 11208351879) (lf 8781713122063677227050) (lf 11208351879) (lf 11208351879)) (lf 44535388872717) (lf 9445818464107210014928) (lf 112162266251316)) (node (lf 1556622) (lf 9003002018649834406036) (lf 1153058410315284696) (lf 950367286131720252)) (node (lf 11289920813158069854226) (lf 7315693637) (lf 141304359002361) (lf 6936723447322287325198)) (node (lf 17114325175) (lf 16040943819) (lf 3309929) (lf 9445498667844487168036))) (node (node (node (lf 9597722763) (lf 1044938474622779448) (lf 9597722763) (lf 9597722763)) (lf 1695823) (lf 112434676557187076642734132) (lf 136355548954736)) (node (lf 127004935774343) (lf 991321) (lf 114852675792889672658288700) (lf 6567779555349635563528)) (node (lf 64325524299827) (lf 7449927719) (lf 3326217) (lf 9445471637450629873684)) (node (lf 1026937276964864197) (lf 139104396091621) (lf 3408249) (lf 1098968476816965668)))) (node (node (node (node (lf 1204359) (lf 6936741474914936373286) (lf 1204359) (lf 1204359)) (lf 99135754527527676485877768) (lf 1144046262788374758) (lf 1474612)) (node (node (lf 113259295359110) (lf 8781532987974186729532) (lf 113259295359110) (lf 113259295359110)) (lf 5436448841) (lf 8121147447) (lf 950352990869733412)) (node (lf 11342766217) (lf 1663131) (lf 1720445434923532398) (lf 8560136001704948105224)) (node (lf 134702322458773) (lf 108807751456828358694338600) (lf 3506497) (lf 9445579723841686962196))) (node (node (node (lf 11074117765) (lf 104465013604394) (lf 11074117765) (lf 11074117765)) (lf 8560226109437932765320) (lf 132507192107217) (lf 113263388508236)) (node (node (lf 954862087049461892) (lf 8781713142954398154832) (lf 954862087049461892) (lf 954862087049461892)) (lf 1990867) (lf 66528305946681) (lf 1098994318964588586)) (node (lf 1548429) (lf 1892581) (lf 8658083961) (lf 1098955282677432332)) (node (lf 3825639465) (lf 9150666052579048063176) (lf 3318163) (lf 8560036937906308562980))) (node (node (node (lf 1188972292462395396) (lf 104465550475314) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 114912724082885) (lf 16443662515) (lf 116560447045686)) (node (lf 1315106070263562277) (lf 974919) (lf 8523849851) (lf 1153051261139943532)) (node (lf 100067639189650) (lf 16443580645) (lf 141304291885304) (lf 1152999578522812430)) (node (lf 1056825) (lf 1941613) (lf 3244397) (lf 7231925407792333471780))) (node (node (node (lf 11476885643) (lf 1153024867290284088) (lf 11476885643) (lf 11476885643)) (lf 114912858300615) (lf 139104664576213) (lf 9298275998224501112872)) (node (lf 126455112851590) (lf 1777877) (lf 139105067245757) (lf 8781388844198808289288)) (node (lf 33538930286629) (lf 16577798375) (lf 3293453) (lf 9445480644649884631060)) (node (lf 1026937276964839556) (lf 16980517101) (lf 3539321) (lf 8560136017098110894116)))) (node (node (node (node (lf 872488965) (lf 855787294433968166) (lf 872488965) (lf 872488965)) (lf 114912455614601) (lf 1144045712696983758) (lf 1687630)) (node (node (lf 10403094675) (lf 8781587031169715273788) (lf 10403094675) (lf 10403094675)) (lf 114912858317001) (lf 16712130791) (lf 1098994318561935396)) (node (lf 15637749925) (lf 761933) (lf 141304358887615) (lf 9445579717244617195528)) (node (lf 1499191) (lf 132506789404873) (lf 3227973) (lf 9002947938064399990804))) (node (node (node (lf 13221798021) (lf 8560136020396645777450) (lf 13221798021) (lf 13221798021)) (lf 5302231115) (lf 141303419363537) (lf 138554572243056)) (node (lf 1769620) (lf 64327135043605) (lf 113643749955257345633878072) (lf 950373882530496562)) (node (lf 1062952877562298508) (lf 1990887) (lf 1056895) (lf 8707709956493916209164)) (node (lf 1414197357230571546) (lf 9150666052579047833768) (lf 3473761) (lf 765702100364902436))) (node (node (node (lf 13490004103) (lf 8781496953679609561138) (lf 13490004103) (lf 13490004103)) (lf 130306155323533) (lf 68727597867123) (lf 112163608428616)) (node (lf 12148088997) (lf 2023641) (lf 16980599027) (lf 6936615357632695353352)) (node (lf 133053122240658) (lf 15906676933) (lf 3187075) (lf 8781496933888400261134)) (node (lf 11953940561512800755716) (lf 13429788193594314408012) (lf 3285391) (lf 8781451909986754379812))) (node (node (node (lf 1207006482449645572) (lf 140750240088120) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 131405532717199) (lf 139104933028021) (lf 9372063014101892137072)) (node (lf 31338833174565) (lf 1007709) (lf 141304224522429) (lf 7674593206973476683784)) (node (lf 64325255864357) (lf 16040911047) (lf 3178789) (lf 8707628896098669903892)) (node (lf 15503794375) (lf 16980484301) (lf 3416479) (lf 9445579732637779984420)))) (node (node (node (node (lf 2483134469) (lf 8707709970787567370278) (lf 2483134469) (lf 2483134469)) (lf 128107668906181) (lf 62129856946257) (lf 2064508)) (node (node (lf 1220629) (lf 9445777904215524180028) (lf 1220629) (lf 1220629)) (lf 1080978823360118984) (lf 17114783975) (lf 116009885696042)) (node (lf 15704875146) (lf 14832804045) (lf 1153061709118619838) (lf 8781587002582412951560)) (node (lf 135252682399922) (lf 136905372803301) (lf 3359055) (lf 8781713109969049321492))) (node (node (node (lf 2617368583) (lf 9445615764733333897258) (lf 2617368583) (lf 2617368583)) (lf 15772278987) (lf 16175177937) (lf 136350717116456)) (node (lf 1269899) (lf 134704738771141) (lf 136905641238745) (lf 127557509644344)) (node (lf 7449403407) (lf 7852597349) (lf 8658034801) (lf 6567779558648170446862)) (node (lf 1024061) (lf 7449960491) (lf 3162467) (lf 8560054952304818077732))) (node (node (node (lf 1138699) (lf 9003074055346641010738) (lf 1138699) (lf 1138699)) (lf 8707800064226900869260) (lf 68727329169461) (lf 136353133035596)) (node (lf 3691323431) (lf 135254427451590) (lf 2072701) (lf 7674512142180183867400)) (node (lf 31339638579221) (lf 9003074085041038983332) (lf 3350935) (lf 738671706507608084)) (node (lf 112713432342661) (lf 132507057873101) (lf 3228021) (lf 104464610951204))) (node (node (node (lf 147339658502148) (lf 1153051255569743928) (lf 147339658502148) (lf 147339658502148)) (lf 1071970524325265550) (lf 139104664461525) (lf 950362884595482632)) (node (lf 57728185999399) (lf 1810643) (lf 9445872513900345131196) (lf 7674611221371986198536)) (node (lf 64325524299797) (lf 9076870068535266164902) (lf 3326245) (lf 6936777493816350752788)) (node (lf 15503777927) (lf 7584211023) (lf 3359103) (lf 8781587017975575740452))))))
set_option maxRecDepth 524288 in
private def p15072 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xae615582b88b5716ec2d545638bc6158a2dfc5f30b990b462f582d08b5f17ac2f445858c0216122c4c5890b91166e2c4859a8acb16bc2b245758bae15d2196c5f1065916b62f885d48ae717c42b9432d8b7e0cb22d4c5c106590bf62d682fc85a316a416845ab8b560b4249ec36501c1119e1a7846685870bac18f82c289530bd4254493b86f2231a229c2af08a50276158809c858b0ab416242c9855a0b2248ec4d5123924e617883a9099111ee23d84c483ef07dc16f49378752130a2c9c5930965236e24f88da926b11fc23788ec87bb0f7424d493383ea0b7a2fdc17903021f722f0c21905bd165e2f085968b4f169c2fd493186a60eca236c495098e132c23688d8925f02b448a41f3851207ca1dbc3b703a124b614a842a925716440e849298b160742493c4d909ae0cea492c305062214122cec5eb0b39248e19d88d70926130a47dc47711f5248625a85e50bff18042ff850c923f134c47144a98932132a0d6c1ad091e12d2163c2ef058d0aee0e384a8841f0aac15d41f383e6083a390c2ed0e41246e2a38495098d23ee2a6891a858f120c16345a78b76169a2cfc6010b3d1c8615688fa85870ab416145db855a1c822ecc5db0bb124762a384950a3d246e27f891b098d23ee23a88fa858f0ab419082c692370f9c1ee88f892331534472491787da0c8c28245f5855a0b1a2f3c5e70be9244e48984b28bef08e418945e78bee179a48ac2ef016d244e1c885e6922306c422e84b291a31234468490f85e602da2c9c8e70bc9126e24d849f067516462c98590921b181c2d0c5db0b41242e24183210a01242622d84b2858f02b4163490785d224161c184b492070b9414a832692030dcc1d948ff8932131a47ec39f06760f7426c84fc91f70c8416348f9892e124c19d458b8b1617fa47bc4dd09b60cea47ac2ad063e0b1a479c2ad058d0b0e0ed82c291df0ab416145b98b7616e20a7c099029d23661cf88d8885b0db41a6842c88f711b423d833a88d3152c24a846908e6135447748f189a206fc27348ef8a3a23b62028409067523ae1fe850e8b1f16e42dd858e91d30bc41d484ca91cf18042ff48e586460fb428148e389221432470c1f50465237e2fb85f48b4b169427385eb0bf1237617a80b691a3133c29588d10a1a17d42fb860291b70db428e48d9892a0e5419d84dd080a147246bc46908e60cea46ac5b90b7617b22c5c6010b15234e250819e91a314ac467c4cf09cd233623e82ed098d232e05f80c4919300940684721863e076c162471d86fa0dec16f43c98792103a254c4a10a3d0cfe19f84a9071503c61be80f086730ce404d81548e370cd438cc04301dd1c1617882de89570bd405c446189561182380c373022215a237fc09903160a4237bc2f1075a13222ccc5af0b311b7e1de83d88d03106c34041f983f2004a36ac06300f91a061dd83d28c670bac16f44cd806a0b04057442d885a0eca078c04b01e10f1e01a83c6898b131416b84cc8b8b178c2e2456b8be615aa2f0c5e30b9d177e12c81ee8b0717c42c145dd8a2e0722283c30d04c113fe27f83030a0d174e28b840e8b030db41d9456f8bae17822b4c04701dd157e07580ed001a0cd408f455b8abe174a2acc5f10b01155e01b835d01b509e6024827906ee0802233c4f3097a121a132c03706ba07aa12fc5170aa5062601b835d03d90366132830104bd005609681290256048438e870d0daa1bfc1de801501b21c641ae818901b603d408581170dee1c1438d83650aae1b7c2b480af067a0acc160872109ca05cc25684670bba177c2ac855b0b86173c1c783d9040609040f54569813215a22aec2f30465155e38d833d0daa1c3404f801d0aae090446281ea8aaf018c1de807d0ade15742e881bf07b1062606c871906ba04b438e81290e1a04ac36a81210dfe00542ab81b50e02062439083450e42139436f801d00c60ef434086330e3f0f6436cc07d0ceb1744323c5af0add18ce12081eb03de0bac16383210c3d155e0c3856881b304ac36a81210dfe018c096871d02521c341a3824d01b2155c2b4c1b50e01155e010818703121b7c39082b700fa0764224c56d04ef178c2cb40d982561b54010812d0e3a09341a381290e1a048437f8015077a036406d833306b61c8427283d90b9e156c2cb81d9036a0adc38082870dbd036609586d5004204b438e824d0252048437f80630216045c37b87050e360d9406c85570ad201f206cc71d0daa09341a381d3077a1c342df8139065a1b6409d81b508921c7c3808155001e004404c808f0dbe09dc0b8825f0c8d0056031800b002a00dc06c80330e321b7c1a3824d00fa15b42ad859703b206d415b870105221c82317c5cf0af3178c2bc462b8692008c06a4291889e0552143c09902a90a0e143862f05220a0c31942878c5e18b4143862a8c5f18bc318828b0c510f0e254842309c219d21dcc06b0786047a1dbc5e90bd6163210fc3b9065e0eda108c21f04220b7a463c3c9082122ee45d80c9046b02fc009422f846a0b5411743c785820d640f743c5878e0f1418948c585e602e22d1c2f301750e4e2d983918bee168a194c39306520e42461c1f504720a5c13e48c18472096a20ac3c9023d104e20a8335082522fe17a80ba917b0ef41e948bb817a032245cc34f075d0f8e1f183f3067522de16e82d700b608c245ac09902a5) (q (ReplayFast.packedGroup 6 0x14dc2a28638946304440a14a2f87e20a74130467b8a6e19ea516c4970995117e18c82e108bd0e661cc84ca89d3133c274497d85620abc0a948f585da23d247ec39f09890e8611c829912fa23f21cbc3a1072e0cea0a5c14b08e20cec240814a94570c642744a2984c6036411c82a4944f0fdc28242b9862a0ae20abc2b1055e055a484c1b112110b1611c829904c107960f282c4944b08e414b896683f707ec16f4237862e08da511c4d50a922392510c033015d177e01a85de943f193c0ea864c925b0b5413e4921870624b21f1c48d1241052e0a583e30a0919160d581b10c8928761c2842a943711042aa4a198082004a4bac2e312e9257e0df81d084bb257c12e4a1780b202a405948f188b223c250ac079142719d41ea428b851610aa4bec2d90625241e173897c841b0e0c17485af041a0b3c48341f7894607da319c4a10c66084c4624a1180b62312507c1b303a10c7618e88f091b71204238833a90f3075443c488991b60eba399c889049a1cca4a9c125105912de2b58560841b16bc2ce84b712a60832506c4a10a39282e24781ab096525fe26a854912fd00be0178484941321b40bd87e68efb1df43ee884d02d21e124abc973075d10de13f843704f90bf601b895685a30b4417e41e79342079a503c03301b52816114821e933f267c0c94a038e3a03b2340c21b0d01280616b8a01034114461ac803103dd09a62508520846f08dc142840104d21442242c35b01b50d561aa848483eb07d43194a0181c6004a1f0c3e1067527fe08789fd808601721c9c28f03aa0e4c193462d851e18b22eac5d50169139e0e0845b09cd27ee18b890293f30b4c05b49f785ae02da4fac2db055e05540d049f38082009c02e49f18bca239c4f649ef832a0644227815691b30b9446c446d8a9611b22f1c4910bc526de0bc89b693db14c446448e3862a238a2efc3590bbd14ae267852a8c670ab431945a588ee13fa22fc45f0b4927ae170831b08b214e42d2c5a5055527a63c0878b02ba1d924f3c3110a05279625082de90af0fbc0e184fe90a311dc17a891a8fcb214442b87e502c621aa42bc15d02b61fca428c7d710a205bc42b49e38a962562471c2e1064d08ae14d822a8bbf0b040f6452b8a56238a1d2c39b07490d5e01883570bbd27861e6833a931b26341c549df86e603b24eec57d0aca013a4edc0510aca15f233cc5370cf12766114805c937f14044df850493af0de407649d5808e03aa4e9c3bb07a92746014805c939f0dcc19d49cd808603aa4e5c04313930dcc07749c78076013a4e2c22500e9270e087804306f203ba4e0c3630719138e1dd841d09c60f4a4dfc3ef0aa526f6035841493770de42b440cd803e03324dcc2f5099526de0b881750fe926d601081d70893112403b49b3803203424d8c04b008e09f24d7c349135626b631783d4931f0d8c1a1898f135510be1e08379085e09cc20849ab803e03424d4c21d04c91df64d4877d02f61f224d4c16502c61d7a4d3c4010a1d26560138994928f0bb4190847511dd09ee20581fb04f523ae18f823905320fa40f1825a90270c8c4a3460784460d4401681ec8b430d341aa84c280d3025c03480128597134c47542698c0e18242d085b904d20b2c19347af85ca0a542ff4707899202e437cc02d06a2088c0f546ed8df21f8c3d780fd0dd91be638380f702061be2383c70701f2204a4d2c5d90b6d268e190832303dd26861ab835909fd267e0ca809902ad235646a84b48c9319240a286528f03267c3c087d902f21d723c0c17702ea1e024cfc8530efa06043e448c9891a23224cec31705260c9a4cdc317051e0c9a4ccc08d0116004a4cbc031132b019c04245f38a0617cc2804487924e121a2edc2eb0bb517ce26a83dd0be5264e26884e69323019c047498f871a26362c4857e93170c3412d4989817a03124b6c96d03ad027605e809c930f0c8c4c2c3f70a05260e1c680510aca171a4c0c273054525fe1f78502844b15e42b64215844a085416f497386e20dbc16f4913924e233e1a789728bff17fc19345a7862a244a2c9c5a7119d143626785930a1925f625988d591aa0c9a4bdc05b0b4525e624084fe92ef0fb446045ff8bfe16c24bac459096525ce1a684fe92e31234259439d873a0e9c19d45a98b5216640eb496f875a132a4b6c59b0afd25ae1ab81ea92d302fc04580c2890f1134243496783ea09ea255c05509550f761f383dc92cb00c44b1c35903d925861d584ca927f0c54170828f03aa24fa4afc1ed06ae0982460c2991181257624a84ca92b7151c26a8959892a14721d2c3a50675255e1ae81ee92ab16842db495383a611544774951838e0312489c9130555253e01881ea929b12840e3819e92970c3413149498942071c2914947924e0c4a4a2c2dd0995142e016802701b1052e24e814b08a50bee17d850a92870cec11f840704f5170e2df85c2928300b40f4439387260ae2486c26d121a143a49fc20f072216cc193493582920272482c35903d523f611c827a91b314fc48248c989a61432340c35103d5180620685fb89aa14722f9c9350a3917c611b82688bd713240e98381041917a601a81ea8bc70ff428845d789321322115c1f504551756014802d0589173602282de8b930e5447e446d85ea11b22e0c54b11b105fe0bf85fa8b770d2c46442bd867a1a02155c2ab0579) (ReplayFast.packedGroup 6 0x15f42b280f704b9014e2bf85890afa159407b80cb12ce1a1400f80d300a607a412ec04f0cf907a615782ad0c0e1aa41b281e90d4e07b4101838d071e10a421284a5095a1ac435586af09e20d520f6c307055a0bfc12e41e9855a08740f48253026d014e2be856512ce1a14069857f0b121a8c07b82ad00a6138c33e8607043a2504354896303da094c1b286af065e0cc435584ad067e0e2c35884190836174c35644e3803e03dc027c03d009d014e4b38685003e03dc02980d3805a00d433e868d007a034a029c6a70afe16242be8565060e0ab417f80530d520d94271820304bb09740f444e3871a109409886aa80a70ab430384e30cfa080c02949678afe16242be856501ee0ab4018897d0d4e259c354860709c619f4101801900a700f4029497d80620ab454282550d5214440f483650d5e080c256838e92cf0ab41ab86ab00620d94212838d0716080c25689630d5d033607b80cf01ee0ab41a583490d4a1aac1ab80cd0d09217e0ac815d12fa1a723c6c0671431034e07c801902ea2774069476582ee217a2cfc445054d09d61978331081d05fe16c8275062505f60bf8765136e1d840bb878c82cf059c4b3859e82cf059c0be476582fe26dc0b781730ec9271e2ad83d8934b019c1398047011d170e19e8363057a170c1c64981887626021eec54907b918960128624933b005c4e3496d89ba2a224aac3490dbd05b618b816c92130ac44fa47e382f618aa203c23f080d18062a4860082970c8c0a547a98a7624222a0c541143918ce056863289cf14ec273442b885626944714627892e0dcc4dc444980c61122312c34b12da16ea2ffc34901a10ce619c83c48be31f8c08087a883cb0c7c0f2458f869226ca193c6270a521892167c58f13390b361428317059a0b3c19389550be114be24682e709a614bc2ff47818f0223c24bac28515211e062f389748ecf0bcc4f243f1853a0fc45394393838e1d9c15d416d85c20e4a0b4c1690f0205840b5816c82fb167c4f4817d12cd27a62cf817312cd06a60d481d0923b071c48e47e788fa0b2617782c882d31e044f4815f02d21f9a549c30905bd07ce17281f293cf0eec1a483d30c5e26ca489c30513cd19ee2a1867a90ff244c28143eb864223ba1f0c3eb07c1218624c84a10aa51fd643f815b10c1149e05780070fe9069e0d3886e88b3149c22c4a9188aa241a1fdc3230bed09ae14683fb04d52a3e1c183e283bf08cc11781df03f1258624c896084e309c4209430f861e096a164c0ad05912a3622e848f034e169a340c0350d0123d605688f49517016c45f49cb839203124bbc1c704d1044e08989ca916f0c8c4bb43c786060f321cac497072a132a1a0c8b700b60f1c462401b80360d02544c40507992a1e4bc86f4876b0cdc1da45f3864213542f9414782c2051a542c2550d012a0e21284ad041604241944a81815e29fe17788ee94fb27dc4dc4a17888a1552480c111120125ae016896a88b7183c22d861e92bb285c00949498a8e2572495c95106222522486c401121909ae13588e28a1b24ac2de445988b2123428648f588fa23d253dc00d01090ae60e98455057108de29b823694f30bc42654a7785e224ca436c27308251e2e1ad886c84330b7c10c80ba86830d043c54a75906e207409c875294e70c7c0ed825a94e317042234a6f914a20f4536c13b1045234618d845911a129ae05288dc85470a8c16182a490bf057442f4a69855e0552533c11b0165299602189d094c701b40474a61841226d252fc36f12e608440f682ed043d1c161d983b109321c1252ec86f0fee03dc4114a5b886a1702504c0bf018525e608180fd0f551e1640d80f70fd905fe3c2817f141105f60be87c882cf059c2cf496792ce05840bb87ca92cf1f740b5884c87cf0f9c4bc4407880e259a4b7c2f512dd29661a489aa94af237452ac8bf005202ba1eec3dd086217ea47dc2f511f5294e15d8a5186222542520ca41018d293e02580ee8b83170426d89e284d709ac2d84a4d838206940e84a4b80ae168a2c5c58b123d0fa61f4833a949302040418012867f108c19f49e1855e0c1c18489e089c70d440f64023804605ec27147938886085410f46778a8619da271c34909c618bc06a422d844608b23c7c00d001201723c1c02500461e4a20fc41f13a5051e225814681a703dc069476786220322116c3510769059617981f90026015c11640a180822642048c0910141058e3c781630ece05943ed416382f6058c3c1478f8fee1e3c0b4885a948f1c5c1048890948b0bc41534011801e004404746778a8a14dc33b4a43849a26ba32dc315062e196a46ac2e711a929060628069817602dc020802900d128fe1a980da947b0ac415680ae8bab0bbc05585d4940f113c0a848fd89aa152415d486d831e281a42cc03b10a7005c02847f58012023a2fac2ef0be9167e2cf87d910b205bc429459f8b3e1fd40ae886c8b3f056c0b187e684d7167c473826a8ebf125c249833b11ae23f2263c2f5098d05b63af816d0fcd13f624885370bfd0bee19084d509f909b6250852284d709b413582cf05f50f2e250811f0796147251dc017067a09343c5c20903ad1e163c2878b02fa1d7a51cc54d11d119ee29e867a85730b8415c4a37817a030a2e4c54d0b911ebe29987ae8b4f0b8c2d34a3584760f324a2c2d5128928ce2a286348c73))) (q (q (ReplayFast.packedGroup 6 0xee43fb801700ea15b42bc85630552227c34687590e020974411468d8fee1ce42f3885884cb1fdc38b80170406099444c821b113e174c154857d0c8e1bcc3ac8981114a106c4c742658fee0d2438b80170492099403f88a50ada15e435580d08ceb0adc2cc85d1068e26d41688061114a26043ac46318d9604ec411810f0d1918b64c089c30eb2171e09c88228b5b271415445a9848e26d22cac7f70e2e008412682b70c4a166c2e980f90ae2208c37987010eb104661b681191261100e31882930c59099603f8675083d032e20c871701962264221843b114a099413382a087a30cf41268a6084cb0eec44f8363067a1c5c1e8889104ca1fdc2e9858f135e15dc2bf83170b5a1624201852f07150f461dd8363067a005c1268209147616542cc85a90b5a17442e3840307a20e341c4848d0632042422b8906819709240658628901b03f443740cb8492106400b820b040e227c448843504ca22943fb83bb0692032a1dcc06300c20ee441e47ed854e226412486318c620a5431447e78492091c451896b11211f7e21e889e8f0f09241268899043a22423c0c10510dd1d7e448824d0c291d3641e8115021e04dc41189950e0f04e43ac46f380c201d22f3c10310dd139e2f384e68d63234430c43b987721d62357c273118d1036206827f0a391ab64e1882287fb0ff431046ab90de1fdc52e810313861c5a2b7c56f02a2216a23ec29b08fa07d225ac48f035612d2354c1b1125227b204ec0a5029202721dbc1ab076e282a1efc3df04b5170e20d85c28a770c6c29d44c38a9629c2168c33d05a112be0e384ae88b30c6c26142e385c61162154c01905510ade12682b681570bbc05545f380622a12203c29b080d086617982188bb70cbc52f453b8a761e02261c53b11e107e60fc823288fb0b7424e8942847b271c2bf41fb894607ea0b2c23d0bb6076c14e80a702c911e62a485f288d721ac416813d0e9907962a5849503ca11f423588ed01a5100643a87df02d6213a1cfc2f508fa02b447a87e7016627dc20041e585da11e41cf84c2815702ac0f2428b87fe0a2a353c5450a7a18da166c2ed08fa02b416687e688031be426442cd91ea1c1a11bc401059a08da352c2ed08ea246a351c49911990ae623282b9116d1a861828311137d1a7e14d840704f6236a185c96913320c2c00945e391261fb407d881a8a6b14d42f1869d834a24a20cfc499033d1a662c581a086830eb41a0896e86170c2c2e645939412004a2c5c2df0e3a293a0d4c58b03510aae2c982aa869b0d3448046798a8a14f433c42b58942071c52882b48cfb04440d1c4a1038e068a291c4a1038e148433e85228d230c041e64085804e1e3c042406f882a26f4037468f8c5e2552346c71d0ad10c2e18580c28d0b2074211881e8af7082c2bd467d89aa155232ac3bb0199160e1c285828c57001c53d450186020c342804453853222dc4d084528c0f249c47240d381a6278a1f4c8cb12b90f7e1ef83e88bbb23e416f417f81f61bca024c04905b20c4c0bf8a628ba71c5c3fb8107113d16ae46b84fe8b0f150c3114583891e23521b3c36710aa1f6c0bb8862876b0ccc1da436786ce1fa40b588808af700f41b289828aeb0b5416b837e8adf0c8426b846f0a01114e186827b124d053624e8013029a114a293c2f5072a235c3af84c6816302c451e82de8a3f003c00380ae80df01bc061451382c21a42278c8750f0e06043ef44e585ea23fa271c49514f112be25081a3125626ec06344a786220c144c244658646289a13fc30d0a3209fa231c31f05da23ba230c3f7064628a2225c0110a4d0dae234835686d3152442b436782ba0584406435785e212542a5893686ab06bc0e842d18836274a15bc3470042075a035c06b011d0ad629184390a3d0aa61a1810701a1097601e80f900a1092e1918260848712640e441e985da0b7a0ecc353022e0eca0e5c50306460212070c0e10de907061a8834f11dd06e6005805c81a7034c307419986b623da069c4db062225440a880d3038213540e2853d018a0c444a8851310b6051e0a2861081c3038440e4033806628fa086c139027a2082069c4d5037a071426d8a5102a219540d280d281c3041c3d540dd856229a2069c145109903361a489ad0c55032e509807e81470c1c15682ff05fa062410d8260812b13943684093821a1c62048c2ad05b20b4c118823304aa0bf2002c0050d1e1a7c0948090800b1a7c002809183961a82038c43107821042002c12f000a014e16980ba800b001434c8043021e0244002869900a6043c021830b060e0ac44fc818d0052004c049870100e1024e35782db05a61aa426484ad0c45014e02989f8812304144e486a880a70ab416982b1015e00a405d400581ba00140ac890910bd001607b82ad019a15f42b2800506960d241a186a50d561aa41ab86070d0a19f400f804e800b001434281cb025e1a82002c0cd00a61a94012857d0af615bc2ba85770b06156435180f70196072c2cc86a1000a1abc069869d0126024434640938052063451e40058d42037415482db01461a340c281a10d3a06640a3844b0126001404a80e106ce0dac0ec83690d5a0ad42d585870372134423085dd0d6107660ec82430496119423184d1094e12bc1684185855e0ac40c1815481470adc05140d3855e0ac40c281548197033402986a5004a) (ReplayFast.packedGroup 6 0x13a028c03d0032090412c88910696081c0eb859b0ace0142038c7f700be01d4120825304ae224439c834b00d620f41148225136501ae093805e80cb1fdc026802500be01d41bc8071047201944d880ef0222227c093832d1079019602f802506f201c4218807504ae10bc14b87390eb20d341dc405f804a032c44f805f00d6017c065826480bf017c03a80251146032c44f833d0482019438b89c3022a00ac411836500ee22642128121107a0ef409c83d50eb2173c02085c500ba080c1c64077822a10ec0a1406580ea009445180cb113e000439c833d002e01944118077113210942bd407780ca208c02f80770eb204e4090883c80ef009421d80751146032c44f80010e72005c02f82410d9621b4090883d0daa15b413b801b1122221c127825101821464189406580ea009445180cb113e000439c801700be0cf4120810b1376275c0908759107a019437983bd07a201dc2b888910406156c2ab818907aa1a8c1c1862280bf032c44f80250fee017c2e980fb0d59017e03a80251146032c44f80010e72007c1208a590afa191c114807d107a017c20a406b8e2e270c0354001800204ac3fb4001824a20f41de824103b21c5c4e1882301f6270c4118365024a20f41de833d02721d64020899104e6226421283d50b96173c2ac85790b8a17fc067838b0002069c49e41d9867a0904154857d0afe16642ad801b07aa224421282551131032e0128075086a0db412e882308ae10cc25b81d9101a032a25bc4330d560092219c075004a097441184570e720db421a84330fee0764090883d096e032e38b80cb0446036225bc075048200f400b84b70ada1b5225bc2030ac6214a219c075004a097441184570e72228c120801f0866296222bc8a302561aac09587f7069204ac3fb843508ae1c5c08d814288af00644d9857d0aca013a12ec02506da10d403a86cb0222275c077804b0e0a0cc413a8411094208e44d8858b05ea1e4a012c025025a09721dcc89f00ea090438b85d300ee082c523825311310cb603a8241055215f432385990452006c44882590e7109763fb8025114a01d41208133024e1ce441e82290ada15e409e8a6f0eb21c042ca406b8772208a012c8a51146009444f806b04ba1c5c1968823024204ec41e43b981fe21ba196c02b022a1b2c0908043107a04f43ac856900ba0bcc38e425d80d6229403a824105a2174432380750482048441e812b0e72018c089c01700f901ae452807504820b442e886470b9e15e43fb82a90e2e01ac41e813d0eb208a439c811314d908a600f86d48227043c0208991144a27ca035c41b07761fdc03a8241024a1ce43c089ae804b0094452812104b90096452825d0fee01d445288a3065a1c5c0128739003e0904089806b0eb2018403e856d0af2297452c406b823601040358a2513a20174285844311ba2812012c11b0fee0904092883d0452208c3838349008227cc431820304462264448841f004a165c0eb432d8fee0d24196873908ae0ee44114457803201d412080f9136610ce2be864700fd0ee63fb80190e0210ca196c8a5024a097641e8a6f04531c04196411980820172065c229023101de00b806110b212dc03b4075819604b422b88990ad6080c3fb80cb04ba04cc39c801f077201d42b685790b52224437c8595913e0d0c3c089aa8ad7032c12e81330e7225ac3f388910cae0a5410287df0cb9115e12e80cb087e0a9c1138127107a18b44528631065b04f43ac425d819604b40658457113215ac196889f04ba16522d4c34b0b510cb638b856b0e72032c1dc832d0fed165621e84028ad704cc0654457819604cc12e80cb087e0a9a196c0190b59032e2e388a30e72032c44c82490c29032e2e387391146032c19687f713521d7a196c0cb10d6227c2e3873911460cb41018787043a19d4448432d90d6227c1538419087622943c0836307760cf452c8a430aee15fc448855b0b1200b448282bd0716229c22b832c84cb179c44f40cb8b8e1ce438b88a30196080c13287590c2a0934448821b113e179c00b88590ac215ac37942658e2e165444f82650bcf042443742659146165444f8981114a106c13285e70c7a04840858a6e8bcf050430640cb8b8e1ce445180cb054d16562e387391146110c3f6821b0ebd09962e387391146099406587ec88671d64379856d0af2179c52c42658b8e1ce4451820304ca16544484119886604622e3c8a3024a04ac41e87f70d1a26543a685c70c1a20b444f80fb0d5a2202416c8990df2224412286148b8f21d42e3468d82561fdc092883d0e2e1a3400c8899109e163c2be8565105a1d6401d813d114a10ec153820300a120b609587f70b1e15fc2c48349024a20f44cb898111222294416813b054e208c1018701109a227a440c759027a229243ac86b0f02227a2e3c125107a0d24435889f0b8e080c10e88910c5a16ec452857f0b1221322e3c027024a20f4153814113e601743ac80430b8d21ae2218229054d218e01389d890bf0914312485580760142427c7f70bce1c5a426c41b138120b620c84430876227c452820913811a363fb87170d1a22442f382810e2e00642c7857d0afe15942c4882d06a20d6444f88a7150621ba416c0310e2e253c0f7820305d6014401c803b007a1d64411870111c22642346c7f70e2e081c12285e70c49097638b82030e72)) (q (ReplayFast.packedGroup 6 0x80c12082a6834f26e424b851b0791034e027803d01a6066413483d104e62604152841309c6017c0c4c4d5130d034e01e84210331013e0a08000807b00f40e581cf009e062410280d30c35013e000803d0396073c08b87ab02361bd440f80f5026e203c1de8189009e034c0288241132e069a0c4c03d103e073c0c4841d1041073e22183251035072e000803d02361bd43a3803b022e1eac125881e807b00f40e78868807b000408d811701ea05040cc8427083a075c09b81d9007a072a102c36d0d5d072e00080f50396073c3ee41d98dd61b4c386871314b20db446385770d5e099c2b986d7007e018404441d78332107421380010282046c08b80f5024a075c0ec803d040a013c3f9824b81ea072a027c06706da26041398083054a0eb41d3804f00bd081621381cf10c90766375870d0e2617cc4c082730e16090415282030c49075e000845701ea00f421681cb803227742c741998002050430d41898002046c45f80ca821b233c3034077897212fc2f0807682030c1418740018002009206dc1d909fd034e40f8427103501ee17682f1031100be1818506802b0c0c4a5400182860054090800104a20004017806b14b6095a017c0cf0003005409084ff000200bc1148001800213fc23480c080e30c942f14001800201ec03882050a6e198203dc44304ad01c6472830d0495005600a8251008313fc114802f88d2161a00ac001026e01c401780150056010402e807b026601aa00ac02f000204dc03d80d3086a10ec2028409002a036c23d806a81a701ec0178001026e01ac2618443033101ee01780ce802b036400a402f80e2000409b84ff0f1600bc0158041121e0172017c001026e13fc1ad802f144625fc2348301064225b417e80d3086a075c03d40d3893617ea017c001026e13fc1128477005e036c06981d70c29034e221807584b21852038c001026e01d403880d3021a127c217851b00d600ac099807681a7033c03ac001026e13fc1ad810d00e200ac242847108ee23b411240718832043421a843b14ea01c440f8727101e1bd440d833d002e018c1de8249142901c60808456800300040a1405f8a8a01d2000c125025601c421a843b01a6228c411883d0fee227c44c80fb0002017c09c8891132e1d62069c07101a610d40e584951371072e12b858681a701c421a82570451021630388e506460ccc4d0830d07bd01c60128415010a110c038846d01a501c60388395064d01c620c84df09fe11d4038829d071901c627f847308ea137c20c896500e2009c3c7805d0396011417a830909b21772042c415088e296c22380cf0752096c04282970451105620a8429088d0e36288838d00e110a61ca8586882b110c1a5c3250695096e47284ff08ea0c8c186896504b50d361bc80ef001a1052102c257052e21ac37c820506991086210868487a30f4444d841d1139108653a8423107204e43aa43d18842108c450438b804e27f21a6c78510c90d2e40d88350276225a14bc297150e204214bc29701f225e43ee42978dd603dc381426984d22254211889284d3109c214889a81b70d7401b814101b5095e14b838b10ce03dc3f742478db20b42103c5cf0af20af410387b9106e041c2dd4207840e0aa43f9813d0e81081e1e8889c81c3011c4c8407181c201c4103888d111e279c385420781c216ec1a5857f0ab60d3412e88bd1075081612b888d04ae091a00ac269045e075c00a853d0ce5005610280151125081610282070e1d005600a810110350d0e19e83430fe1127e002868b02721a6a22bc6d702721bf20afc4330f96057c3b0443382ba05d43bf442f8ea2205c09c8832885b1ee43d581390e810e2e1c5829680e31fc43f987ef0dd601c43f5440d881a1fbc37581090fb910362068103020a1c3a206c867020e1c0a1e9c89d106e0f4609e875287730c244e687190086017411381f6872b03841c6c29b02190e2e07f80fb0fb90dd604982f50729075e134837503ae207a12cc257112a096439b4247848e1cda1bac26900fa040444d824d0e69066624a8959098a25141bf819884ff0d8c16b40e181c209fc07d81010dd50d3645088390276207a196c8f909950b5e1a18107131a0aa215ec6fd0e2604f436b427f8fde1c3c07c881c83d30ab40f4426991161c2c080881881e309a406880f1141a128413f82d50b1503c607880ed093e1032134c0d104d2148416b8a02853727cc14d80a0852f20743d58105102109964bb89d484bb0eec1e982bd06921fba12cc2471119095e3998249048a1cc2129c701027a1d52086c10d1042203c09e8746821b094c086813b0ead094e41d813f0e95094629e8640849f0d941c542298a6e190a112c5430a6e19a20ecc4770909075e1268726834f206c122881882671254474407f86ea105a03dc5430cbd00be2ab832309fe140c017894a800701ec001807e81a30b6c184851c819f14f429b866a8197150c33340c18a86187203ec6d30e220934385407780ba0bd42e640758c6e14e431a40718412170a035c53d0a8618ea032c71109c21c5202fc20510bd01461a489ad0b1d013e49381ca804b017c09680250d561fdc02f802500ea0904027871700d620f40998739003e08a42b6857901a216ec1a18891113e046c111842c809f1fdc02f807504820064032882300e22264035883d00a21ce4114856d0ac6) (ReplayFast.packedGroup 6 0xffc215404f8b3a0bb42f584628087187c02780430c21013e24781ab0a76012e49786188087071c0d1809d095e038c1f440418932068201fc3830c9500ee1748a8e804b078423e401d899e123427387a8802b0c6c155400d804a0006000800d00761c0400a810f138627340a183ef0952072a00ac00d0076010c00089d5003a10c401f80150e0225dc02040438282007201fc01d07de000200ec01d001a00ec380804701e500ee00680010076010c08789c3025a27344e481270952161c02583d3020a11aa01dc03b00d6000401f804f0076014402e812712b2136c21e8419025a0f8415e804b07a60d84086405d887a0c9c093812d057a0f4c083804a80a3050401f404f800210c401fc6a7007700041f7801d00020fbc006800100ba014431c895b07820de4208803b009e00fa028c05d00a2000202eca31001901461fb83f507ca2914196404f91ae140201fc03f04f9012e3f98741027a1ee201fc2d505ba1682006c00d007210c4000403b8822248c46b8501125900e62a2861a803b032c29f8a32801b0004093800c8033088c01683b303da176a006c00d002b04b4000400d802a1a9c00a800d0a8a256c065400d802a003400086790cee0fdc1a58a8b054d00560a0800d82860004006825107ba08a2006c001087a10fc0384007801a277a000c0250002005409080070222043c00c8039024a24ec13389bd003a1fc444d87110e6e1d54154803b00c215dc2b98088803b001c0008015021e044407a8121034e007201cc001000e04441e8801d8c3600660a08006801b0dcc01f89c8800f050c0008015069a001c45084190002005409087f1024a006444d844706c60434388801d00861c6438d837d06f60142003c143000200541a68007003a005401c83cb001a034a01cc04d002a049400c8121032d001e00a81250032007420c80010242013c38c80ef0da61bac389870f000e003402583cb007215fc2ad825d05a2137c032824100fa19ec1ac81ef093207a2027c015024a006400e844700020cd41be837b01d2013c028c07500ba0144068876680eb002408f405180ba089c2548a930cf6140c17f81f6809f005409280190832048436986eb0e26034c01c857f0ab6097426f8041881a0c9a01cc015024a0064090840d14b10076000855f00290066000837308862724003804f119e21fc02889a300e900560008019026e024c00e88390002006409b810b0182226c00a83791386275c21d80ef0e222254003820b007201ac076849900f6132a00ac01d0002006409b88390182226c364810b088e0214388801513aa03ac020810910d10216021802b010a0172060c43504a6228200ec001003204dc085801d06f203bc00389d71376066401cc0db0181000e1ea85d10c8e000a00ec001003204dc0858143003a00e40008019026e042c00a89d5019e03ae2548001003204dc08581cb13a9033e0008019026e042c00e804d09fe1e2c0594015888e04dc00080eb00d6033c4ac849501e2132c099807b002a0a82075c04107a60424235401d803a000400c81370127042c0a1401d8072000400c81370216111c00e8043005601741ba8093139a0bcc10b837b152603aa00ec001003204dc08582bd13aa00744bb80ce839725dc33d401d8002006409b810b00721c3c36982bd0ad20dec37e80630cfe1c4c27f85fb0f161b7400e8247044a1c7403d807c81db08bc12c80d90c5100e600c8137000200e41b9835313c2042c4e489df007f012c38240398002006409b835306e6042c4e48007009e28fc27f887f124e1a4446d4019807e000409587f1007203d4088810f0282226c4348711055212c400c857d0afe15942c480ed039626943aa88550406082415382551119072e44d8269112a082c19440ed913622841e8827e807300fc41c814302561fc400080ed086a0de44e1843b113603bc388889500720aa400c81070416276a076c41902561fc436480011142094c44d844706c60434388838b010b1c64113871c80a30c8c43f403f807e000402880850396269407641cb810a000402889c3007e050c07a810b0c36069e21187ef0e1e1d4c00c858f00762772076c2690c350216000805106f202140a08568810b0504028843b00020de407680ef0c5602140ccc393019d03ce254862701e5014601f805107a2186a028c141007e111c0008051053609940958197881a08a2028c03f088e0004095805107161c644e680270772089c25480eb941a19ec28182ff0e39014622383d100a20002069c00112ee03aa028c2bd01a618ac120825500a2227441d888f067a0ef410383d480a30eec0cb813d0ea601443a041978f7220dc028c10700a1034e15e80ef06c2034c44e87f3021b0b5c08384a50b0d034e06987530e820b5c083853913cd034e09e87b9106e0b5c2588952807f034c0008111007d034e0008111028600040888373139218ac086804f80d61704067403f886a050a000c001004900f61eb832b07b50006000804f007a1a1430d400181a6013c01e800103320f444de83d10242049413480f50396226c39b87550fe20d941a1803f135622142bb857f0ab2162449e819710d212c41c78203054e072428c8987034e017a0e5c121024a09a407a84230ea61cd43f7806114b2007c2be86470aca072c387807904820934153821d1115072e030885900f2)))) (q (q (ReplayFast.packedGroup 6 0x28bc26486bf078615543624005838227e40c38043040604ac090812d000a073c36481b50d71073e0f286c7039e1a220f2c1e5036a1ad20f2c1cf036a1a1a0e7c021049a112415b41c586fe27820e0c2ad056228844fc416785261852042c089010a02640b3860e8353000c3e441818c2a0a3c3094089811205f430741599312266406341138a6e08da012c407055a0bac0fa81fb093a00941cb822a81fb137412240f98662085a03cc531039d00ee296803a803f06c400f407387e60702005ca0b0c210026004800b0389015e02b850b0025011e0088067008e004a00fc1a50ca500660f28356802f1264081400393d2000c09780fc8007007c4f481310faa093c07c80030fa6005c3eb841b0c360d8c4f481310faa106c3ec84ad068a05a40a0807303da11141b384e1117a173c2e2813b067e0e243d38109003101ce1b1841b095a0d14124841f0b9e171409d8a8307121e9c00cc6e70406299200bc01f0fb2000c3e984ad13d204c412780f90faa0d1400b8419087210ec1b381ed09c201cc45e4017803e1f6400187d3095a27a409887d5049e03e41de834502d2056400b80190e7e044c0f6824907aa01ce2e785c5150606a437389c30f4d006609887d502721e9c4e186e7021226742b085bf0495005e00f80030fa6093c07c89e902621f540b48425084607b43ed8017048209343e7803513021cfc09c87a70f9a270c28b820704be09c40f581ef03c208ba00bc9e9003e04c412780f900061f4c3ea842503da005c1de87d9068a091c36a4017802e008437387cf138608743d382a504e604e439f400393d204c412780f9003e1f540c080030832006412887d704a6018c03987cf004201e2089c2730546112a039c3510436160408d81130dcd00660018419003e27a409887d50302093c07c806300e6094c03c801700421b9c3e7811b06a20062129c01f13d204c43ea8181049e03e41de87d9068a091e2b8855b048e0f62001c01f13d204c43ea87d9068a093c07c83bd000606060b48241049a0602128c13d02761cfc38087a6849f048c4f4418184921f3c34081ec803f060407e89e90246007c07c424b917a091e26f807a803f04c43b281af00c6007c1a489c51355060609789e881fb03f40c04245878a2562121c2ef14fe17a447941818e460584392417981ba08120bac1750ec620040bc87e082eb05d43cb81770f1105d60ba818110f505ae45487f902d62172118c54d12c108be17684c9058208c2114c0430c1d089e08f869884470d1c36f4221926a0722109c1ff0425085e19a823b1025084e47c81e8841f0004365420b800220f2104c6630cca0e0c32c40f981f21ed43e281610f6d081e28b8274840b081434986c302d61aca102c2050a261a5a102c15d02ee1aea081c2f5099103f607e872f02d61ca207ec15d02ee1caa07cc0f91062057441540f982ee05ac41440f7820603e407e80f681f31c2407c87e8800f044400341f78d2a0c4a0f6c7d1100205843f041e1892a090a00ec31905ce00720afc531037a1aa2067c0cf02bd077e181898a83bb1bfc14384510a0907660008886811f023c51b41d785ca266a0e6c1cd0001074e0de845d076d073e2468910839715341f685a4838b142c0ef41c38426088416f41a981fe093a02ec1c7094206a40fa88fd09aa09b40b882c70642104402e88d28353070c0e282ad05de27940d488fd0a8e07f429181c704f222ea0e2c2ad05de27940b882010942173405d41c389aa0aea0e0c32108fe07040f1835e837318bc3f14171855a0bbc0fb81b909460cdc17782c7038602ec0b880b683870a1c05b41b989460cdc16380e503420a1c48a413f827e1e9409e873a827f04fc09d873c83530c842ea41a7835e06c431f41a388ea13920ccc413079906460c8861a82e329940d0415b863e29fa067c77d019e05c40ad875c832f233c4804103902a1bec08187b2832b0e6c516419380aa02ea042c089013202120c8c9030c25063624b82f1073103de07b86f083071d3c3a480f70e890596184892706ee0b7a0a9c317120d03ae29f80ea8297000444f41338002216a093c28d0c2d04960a98166823f1bfc14880b9021b003c0dc402b815202cc01580290111042e0218a25064622dc11c83ed0816077434f89270a0901c603883f081e7126451c40f180f6155400640e381c6148a077c2f5038e2902076c2ad08ea251c10884c881d70a541c188d481c70fe429f892081b7114c47240d98086267a069c04313dd0346299826a819f05bc21940cb808623ea060c10f071502c602183e68157010c48540938086119a044c04303290216021819280fb010c0c8407b8086071203ac043029501c6055816480cb00a405840618a9a149a02ec0dd0671000629280008087070c021861e80a329ac2c9404380ba018417a852909a20c6402181bb073e237405d809f031a060c02886190c220b8448f84fd0c060a041c888df041e13a40e98245079e185409780d880a30bd424c85d7127206841d58a648087187c0288065008623740c6855109c9019602e8061837624bc358861c80bb010c31040518c36010c33c86210c2206ec18c84d1092206a43d7860d12f6184a021c04300ba1a9c02e8495059a0bd453588dd017602a40c684c90702186c30c830b00a2185a02ec4950a9623740c684c68087010c30e4051851a) (q (ReplayFast.packedGroup 6 0x132029c003001a13fc30d8039023a014c072860f081e1fd43f2841b100e05bc43e405980060264158800f07ee04dc0418a37131226440f081c914ee06844ff88be80a7039446d404d917228c41b781a0808b249c47b854e806f000c000402180060732003c021006d000e003861d0a86000a01bc6ed006e05fc3744037820e17c2001c003045206ec01b8131000e01ec30e8a530c220b9c1db845508ba0bec30c4027804e1e32021c7a10f46106c3ce403f866e0ccc4938464806b0eec4214033807e1942003c8bf11ba00cc021800705ea000c0148a3d148201dc0f084ca806701ec003800309ca010c11484c7098a124c4fb8033116a0d9c2a2861b0b9201840988123086a0132003c0070006299c53e4007800e00d403d40078006001c2624035808611d401a809714a900d627d84ef025e13e400180950086235c022823b04c600d451e8312808b13ec23a84ef0086147c27c8003012a235c1148341008a045c1d5811b0972014c100829f0506018c02c81f701fa061435b815d0d79014e11f80530625018e0018341012a080402c81230331016617a830705bd011600184fb08ea0bd427780950086235c25484cb12920b6c189823f0392112c06440218dda0414022400380f613cc00182290042069402c80170c210166114802103621872010c0370a92151c0978129024613d42798229003e137c114804300ba071c3968873080213c44178063077a008404c80af006a21c2025c1c910ed007e00f861b0c3a1844247804b0c26236407585e505f20bdc2c28147037a06da025c5250c361554308861d05ce0bcc025890f013e06f4546861907d611541db404b85ce007c308890f013e06f4546861903b6074416786148093150c3324007823622fa001c003000e113c04940078092286c003897b0092019c025833708820eba025c0070006010c1438a66800f13dc0018049000e0264025810d0165012e001804909ee001c04c890e800f010c0aa8337076a0bcc05b85a3005208b4540400380b208a409484f3040a012403384410aa6001c00183b1043e012c1b88766800704a4024805909e6110400382290006010c08880d7019d001e02c84f3088208a4094820500ce026c00380d681370124220855300b208a409484f302d2027c10284f700ce028c53f82ef12ae084428a840080b3286c024c44100f602a406e84bb098212f409484f709da03fc1d6839b00860b7c04d8287029e016402480c280b3042405f81fd029a016405d409b81fe0b7c1d6839b095602e4100805901da026c11a40ed84520c4c1fd826f080605d2054c0dd097612f4094807b0a8e08a407680a903921002084c193040102a611480a9000605740e487fa81db04440d040dd825212f407f80dd00ce130425d80ed04320eca07fc229008605e2076c22900860cdc4b98287040903760338129097a130425d861b0452010c0b480dd12e60ecc53b8215024e05d206bc861034100860108347049a1c7a067c1b10c91019e076834f06a2019c50d84f714fe0d4c19980cf013e028a033c0d708820d441a783530666010c1d180ff00ce067a07fc07b025e08a4021815108c2167c201816a81af035c076c44110c20ccc0218143023604440d082870165035e06b834f06a60ccc067809f00f6028c2a381c88147149430c80a30c39035e1a8834f05de0fac03d40cf8452010c0a88168815305dc0b081a8814f11fc23781710675028e3088a8d0451025617a8194812312a417a818d07360dcc08f8040810b0ab414c823911d609ec409406d88aa215a033c28711b90196226848702e21222027c085024a183a00ac61f002a1882026c301078d012e0d781b1034a19b201bc0370c41011607f81090dc50076067877c802b14dc00a86110a56182c2c8801d149a183a00ec04b0c22007430e81ab05c5007628482f50392290200ac4cf09be14dc28481bf003a0274497861905c2234430e82f511ba22fc24c809f0152013418580150c2e11544d3801709ca18141c085510b3a07cc49c8612803b06fc26785370c1e007430e82f511ba22fc24c809f00ca00a422f81f105b2011430c80a70616004c30b80bf0226269c06186150c06021c033806d063e237c486831314560a041e7802e806f00dc11481bb0a6e184434e891e806f024424c807b006e18640f481f1128e11d419082ed0a6e068c2a6861b01da175c165861306a218141728295009e090a01bc4d30452010c0dd853705660c5404a850f0c12182c2dc859106aa183401b8a8b03210256021850907fa00dc30d407993e201e2048c22902be187201bc2f501e622fc118810d14ad001601b8005055a0bf418382ff025628bc0a1405f85b20b6c0e24037806e137c00282ad05fa0d7415782d905b60b4c0968117022a08cc14e812901ae122c37b855500be003404a86ce806f0ac415680910086001401b80af05fa04d418382ff026204841304091800a028c0488005043a05cc0c788c482e7001415884cd000a048610e88c481470ab417e830705fe04b40514091812204b417f82ad000a0bf4183821d014704ac130409181460b6c16984c9025a0c2417f8505055a001417e830705b202441198121145e285c02f800d0d061b343688109095a05cc33780d70ce1028e09680050256028a090c6c10d860ab400282fd060e0b6c17f82d30146) (ReplayFast.packedGroup 6 0x183c03d81bd0006008c02a403389be01dc26a82bb001e008430984a500720e0c01982090356014c01e88790cb900e625280370c260ba40108053007a22ac50f84b50bda16e40eb865d0cb6240a01bc4d500722222011c1450065003e26f807711fa152401f8043007a184c0248037004601b4007864e80db00dc47e803f0a920754326800f8356003a024c4a511fa00fc2a486130cb6020c147806d0c9e01240de848f0356183c42b845502a5020e47e803f0a9219342a181bd091e06ac307885708aa0604483406d8a92150c0de816d00da183a011c037004501fe0e981bd006d01f60de860e80f718740778077037e184430e803700ee0c6430980750c36240c2db85d90b7a16442d988df05ea12544c98455020629341c0860f117e00ac1458a6b0616185a03bc61d0c3e008430986a5123a1864308807510a20c5430d860f120606940de850c802f037c00b407585ea152c24a8a5b0995001e0de81c9000d000e001814a80e7000c0e540678006083a032c00308c9018e00181dc80bf000c09940598006076202bc003122d0156001856e801b000c006405380060622027c0031249013600186a08097000c15c4047800616aa022c0031225010e0018478807f000c511403d8006079a01cc003119d00d60018918804f000c44140238006224200ec0030a09006e00184fe802f000c411400f800621ba003c003110d00060018001000e0fdc09b8989018e009c05940018006003c0c483f70036072409b80070002005c191850309b2020c508801d032e066c4ff8052803b000c003800f03120fdc00d81c9026e000400b861b007213fc25383230a0602cc02a811b149212a449a860f00ca09d4021800314de05ec00e401b801e00040a180178006036a000c00306460fdc007850309b213fc0c48137000201fc20b8413065e10ec0b281df057e0bcc4b240018006003c0c481c907ee04dc00b8255000e020c12084df0046000409e813b0042000c09b803500360074023874480371e0c00d4035904e011c3ad401b80060d244aa85cf0af217fc06a80f502c6050c0cd844300c6060a000c00304aa06241fb824109be0004456880b116622943d181b90445000612a808307ee090426f803902820a7422180010ffa201440482230b9e09dc00d86ef023203043a181390f61000600180390002137c01a803f0f3d00d64aa85cf0af21f8c3cd8791055216ec37080fb01821db2011c003000e0fdc12084df0416008c42587790f86211c01c87e3083215fc2ad803c8047000c10583f7026e09540c480070106090426f80350072050414e844300461efc3dd87c1067a0eec1ec85cf04ee006c3728119018204fa011c03909be008c3bb803f82f6183c065822480470d241dd83d90046173c3ba87710af216ec15480fb0db603043b440358f8e1dec41f88490fc60d1c1dd823c802f000c19183f7001e140c26b84d909fe062400381370482077c4d08017024e186c22389cf006a089400e8a6f007e1dec425884902f6195201fc04511661e8c1de803e808b0efc09d876f104e00fe0bd80cc803b202c3d9813b0f8d005e00189a109be005c01c8447139e00743ff87bd02761eb201ac7210752259200ec0030002137c00e8841115e04ec412401d869200d42e785790fc61dcc3b5813b0f29005e00188451132200c458803f0f31003e001800707ee04dc00e801709aa071c03e80d302ae02f41fd800e806b255401a83d8802f005c00388dd0aa5007600388dd002e001c2a9800309aa071c3078465140e007200bc003000e0fdc09b83230872005c307817d09d6007414880bd0742003a00bc00700fa000c51183f70392110421c8007026e05240cd819d149202242758481146a01d402f8575002d00fe34787e2802f07fc16f400780060fdc09b804d000e005c0018a49010602bc23a805908c9005e001800707ee04dc0268083015e0bbc03980170096000c177807307ee13fc232803f009e05c4022404b8006288c11281410c1e069c1fb84cd00ae13ac032804a80af000c51188e5088a10e40808a35014e272a00bc003000e0fdc09b804d0c1e020c05780170312017400f40178006154c0de800c800f000c02683f7026e005c0038003149201841fb84ff088224940a0860d00c6030a003c003002e032c5118225002e05043068003002e0fdc09b804d1492018400384a70186038405080f6800f000c00b83f7026e013452480610102111421c844109d628d446d8063000e015c06185df0201001e00181ff07ee288c003855d01d2177c08081c90191018e07080a1000d0186001823901b607f40468436802f000c026809f07ee04dc00b8455090611dc0c5806103122534292861d0c2218640d5848f0b4d0186001832307ee11dc2a9850309b20c2425380830316020452488db02860154073811d12e628044e5401780060fdc27f846509b2135426b855301b2005c1d2814280b3136405782ef00e6084c493400f801e0182026c003012e0ac41fb81370102013426a83fb00b101864c88a3680b3003c047404d8006003c1fb81370102023c001832307ee025c02c82b101f2013406d808508722894052860f0c42184c30e861905d201e2026c0030132186c0a185530a0613fc22689890392013408781a10946103c46d860f07fa1f92026c0030aa613fc0a18053073a))) (q (q (ReplayFast.packedGroup 5 0x6c0038091008d001600080030c1e1884269853705ce01e44f681b10c3218142d7897108aa056c16181e30c2600ec30d83ed00ae013c49380c502e20722001c0010c42134c1638619062a000c19180050c26002430e848d13da14bc3d786030512186c1c8861707da018446082c5009600c4524831102b202941104009800a184c00082c70c320c5431084d30a6e01cc30d89030b62239c1fe850e800b002416380050c31002600082c70c320b8418a862109a614dc30e848d13da14bc019860505020f8c17985af070225ec259860d08aa0e1430d804d00ca0fdc08580c3005e002404080a1002207e2001c001058e186417083150c42134c29b861500060bcc002861d0a5e00cc1408167050a0f8c30d861707020074470822b018a030c0e4802d013a2662002c0010c4211dc0658a6b0056292c30d80510026021c04580d10c2d000e0008615062a188429b8613030224fc297809f11ba1872000c00b0c360084001800f05e6003430e801700ba148c30c83f90032049c0b38023118600144de80008033186c47185b70bb215040134017801a003c005861b0006005c00c400d801e151c428807d00190066308861b004218740d580190c1e243c0de8147003e053c02f4019858e25ec30c860d062a160a00bc00305e613540938167144a230c191806f0002001403485f6801f000c0078a8b0016050a007c61f037e03c4005c003001e186402180190c3e187429e81bf05ce01c430a8017087200dc18e85f91256002a01bc61d05d60ab422a845b0bea0b240568305016a031428a81c2802f006403886150c3a010c30f82eb055a00dc22a845b059202b43198a110c2218345018016806f0b9c18e85f914a6002e2d7800a801f000c18a82e1006e00fc47e836b0c2a184430e81ab091e01fc2a1860f001e0da44ba8616806f000c30f81bf09a214f403a82f30c3a11644f585fd013e164405a805b141e183200ec3ef008a15341888305003a1154010861d05ce00dc4b885e511ce232201bc61d006706cc013c97b0c19008e2508932801f000c2a48601080e02c424d400380461844001861f0c2601ec1748003094a01ac007860d070e06b42f785910366257a007c141001d008e15a800f8006003c0df861e801f000c03d84a501e1000e011807b0006151c00780210c2600cc14a861911c616d42db85af0bb2038c1c182e9096a1842011c613001e008403d8023006600dc01e80030a8e009c10f83210cfa00e201ec321038e00e601c82c70c8900e614a81d10b1a0bbc1064037837a0b1c3074033801e186a011c07b001e184c1c1861a8007003c01084d5057600cc35280ab006e) (ReplayFast.packedGroup 2 0x186c2a6805900ce001c272896103c203cc11340098002183c31081bd0a6e044c16585350c2e182430885b90932237445f89fb005228f453b8612800b000431085370006001430e80090c360c8c30781bd059614d430586110b22237445f8355005218341fb8a8b00c627fc02040098c1e153401a83ed09b2)) (q (ReplayFast.packedGroup 1 0xc30780050c2a0c5c003861d05ce01e4297861902ce060414283210baa186c30b8159004a0722003c0010006183c31080050c2a06f429b82f50012) (ReplayFast.packedGroup 0 0x400a80010c42)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15072 : (runProg 6 (evenMask 217) (s15072,get4 s15072 0) p15072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h48 h72 h78 h87 h88 h92 h93 h96 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u32 (R u16 Z787 16) 32) 48)
  have u14 := (R u48 (R u32 (R u16 Z793 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z796 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z797 16) 32) 48)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3977 u8 8) u14 14) u72 72) u78 78)
  have u81 := (R (R (R (R Z3978 u8 8) u14 14) u72 72) u78 78)
  have u33 := (R (R (R (R Z3979 u8 8) u14 14) u72 72) u78 78)
  have u97 := (R (R (R (R Z3980 u8 8) u14 14) u72 72) u78 78)
  have u76 := (R (R (R (R (R Z4733 u8 8) u12 12) u14 14) u72 72) u78 78)
  have u79 := (R (R (R (R (R Z4751 u8 8) u14 14) u15 15) u72 72) u78 78)
  have u86 := (R (R (R (R (R Z4753 u8 8) u14 14) u22 22) u72 72) u78 78)
  have u23 := (R (R (R (R (R Z4754 u8 8) u14 14) u72 72) u78 78) u87 87)
  have u29 := (R (R (R (R (R Z4757 u8 8) u14 14) u72 72) u78 78) u93 93)
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have u31 := (R u32 (R u29 (R u23 Z1574 23) 29) 32)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have good : Claims4 f s15072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7477,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1833 u97 97),(R u23 Z2807 23),Z3881⟩,⟨⟨(R u86 Z283 86),(R Z7768 u92 92),(R u86 Z283 86),(R u86 Z283 86)⟩,Z2049,Z2990,Z6006⟩,⟨Z999,(R u109 Z2315 109),Z3207,Z6833⟩,⟨Z1327,Z2628,Z3498,Z7246⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7536,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1878,Z2845,(R (R (R (R Z4767 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z7791,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R (R Z2097 u72 72) u112 112),(R u107 Z3044 107),Z6414⟩,⟨(R u88 (R u86 Z1122 86) 88),(R u109 Z2361 109),(R Z3262 u111 111),Z6872⟩,⟨(R (R Z1410 u75 75) u92 92),Z2666,Z3684,Z7289⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7619,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1943,(R u88 Z2884 88),(R (R Z5086 u14 14) u78 78)⟩,⟨(R u79 Z764 79),Z2201,Z3095,(R Z6554 u92 92)⟩,⟨(R u88 (R u86 Z1240 86) 88),(R u49 Z2525 49),(R u32 Z3282 32),Z7073⟩,⟨(R u32 Z1532 32),(R u113 Z2708 113),Z3773,Z7419⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7729,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1993,Z2968,(R (R Z5171 u14 14) u78 78)⟩,⟨(R Z960 u17 17),(R u48 (R u43 Z2243 43) 48),Z3169,Z6761⟩,⟨Z1311,Z2575,Z3352,Z7193⟩,⟨Z1771,(R u86 Z2764 86),Z3847,(R Z7447 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7483,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1853,Z2818,Z3885⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z7776,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,(R u48 Z2054 48),Z2996,Z6066⟩,⟨Z1009,(R u109 Z2323 109),Z3211,(R Z6847 u92 92)⟩,⟨Z1342,Z2649,Z3613,(R Z7251 u92 92)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7578 u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1882,Z2857,(R (R Z4868 u8 8) u72 72)⟩,⟨⟨(R u76 Z499 76),(R Z7806 u31 31),(R u76 Z499 76),(R u76 Z499 76)⟩,Z2102,Z3063,Z6430⟩,⟨(R u88 (R u86 Z1132 86) 88),(R u49 Z2490 49),(R u48 Z3267 48),(R Z6982 u92 92)⟩,⟨(R u32 Z1418 32),Z2671,Z3719,(R Z7401 u92 92)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7629,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1959,Z2893,(R (R Z5124 u14 14) u78 78)⟩,⟨(R (R u79 (R Z776 u75 75) 79) u111 111),Z2205,(R Z3102 u92 92),Z6586⟩,⟨Z1283,(R u49 Z2529 49),Z3292,Z7094⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R u113 Z2720 113),Z3800,(R Z7434 u92 92)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7737 u92 92),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z2017 u47 47),Z2973,(R (R Z5191 u14 14) u78 78)⟩,⟨Z982,(R u43 Z2250 43),Z3182,(R Z6783 u92 92)⟩,⟨Z1315,(R u49 Z2590 49),Z3372,Z7202⟩,⟨(R Z1779 u97 97),Z2772,Z3860,(R Z7452 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7522 u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1866,(R Z2836 u87 87),(R (R (R (R Z4756 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R u1 Z414 1),Z7781,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2061,(R u43 Z3018 43),Z6306⟩,⟨(R u88 Z1022 88),(R u109 Z2327 109),(R (R Z3236 u31 31) u47 47),Z6852⟩,⟨(R Z1354 u92 92),Z2653,Z3619,Z7275⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7595 u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1887,(R u88 Z2870 88),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨(R u76 Z606 76),Z7839,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u109 (R u107 Z2141 107) 109),Z3070,Z6446⟩,⟨(R u88 (R u86 Z1136 86) 88),(R u113 Z2507 113),(R u32 Z3271 32),Z7002⟩,⟨(R u32 Z1426 32),Z2676,Z3758,Z7408⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z7694 u92 92),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1980,(R u113 Z2937 113),(R (R Z5134 u14 14) u78 78)⟩,⟨(R (R Z906 u17 17) u22 22),(R (R u43 Z2225 43) u47 47),(R u45 (R u29 Z3115 29) 45),Z6710⟩,⟨(R (R Z1302 u81 81) u93 93),(R u113 Z2551 113),(R (R Z3314 u96 96) u112 112),(R Z7137 u31 31)⟩,⟨(R u32 (R (R Z1647 u24 24) u31 31) 32),Z2755,Z3816,Z7438⟩⟩,⟨⟨⟨Z244,(R (R Z7741 u31 31) u92 92),Z244,Z244⟩,Z2028,Z2979,Z5650⟩,⟨(R Z986 u81 81),(R u107 Z2276 107),Z3195,Z6792⟩,⟨Z1319,(R u113 Z2604 113),Z3380,Z7220⟩,⟨Z1784,(R u86 Z2776 86),Z3866,Z7457⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7532,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1873,Z2840,(R (R (R (R Z4762 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R u65 Z440 65),Z7786,(R u65 Z440 65),(R u65 Z440 65)⟩,Z2078,(R u107 Z3035 107),Z6350⟩,⟨Z1031,(R u48 (R u45 Z2332 45) 48),Z3252,Z6863⟩,⟨Z1362,Z2662,Z3639,Z7282⟩⟩,⟨⟨⟨Z88,Z7601,Z88,Z88⟩,(R u109 Z1918 109),(R u88 Z2875 88),(R (R Z4900 u8 8) u72 72)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z2176,Z3080,Z6518⟩,⟨(R u23 Z1160 23),(R u113 Z2515 113),(R u48 Z3276 48),Z7008⟩,⟨(R (R u29 Z1490 29) u31 31),Z2680,Z3762,Z7414⟩⟩,⟨⟨⟨(R u76 Z181 76),Z7703,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1988,Z2958,(R (R Z5159 u14 14) u78 78)⟩,⟨(R u86 Z926 86),(R u107 Z2232 107),(R u109 Z3139 109),Z6742⟩,⟨Z1307,(R u113 Z2556 113),Z3320,Z7144⟩,⟨(R Z1756 u33 33),(R Z2759 u22 22),Z3829,Z7442⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R Z7753 u92 92),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,Z2041,Z2986,Z5871⟩,⟨Z992,(R u45 Z2301 45),Z3202,Z6801⟩,⟨Z1323,(R u113 Z2614 113),Z3491,Z7224⟩,⟨(R u107 Z1819 107),Z2787,Z3876,(R Z7462 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z7478,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1837,Z2808,Z3882⟩,⟨⟨(R u86 Z292 86),(R Z7771 u31 31),(R u86 Z292 86),(R u86 Z292 86)⟩,Z2050,Z2991,Z6026⟩,⟨Z1003,(R u109 Z2316 109),Z3208,(R Z6839 u92 92)⟩,⟨Z1339,Z2645,Z3553,Z7247⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7538,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1879,Z2851,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z7793,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,(R (R Z2099 u72 72) u112 112),(R u107 Z3045 107),(R Z6418 u31 31)⟩,⟨(R u88 (R u86 Z1123 86) 88),(R u109 Z2363 109),(R Z3263 u111 111),Z6935⟩,⟨(R (R Z1411 u75 75) u92 92),Z2668,Z3708,Z7291⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7620,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1950,(R u88 Z2885 88),(R (R Z5087 u14 14) u78 78)⟩,⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),Z2202,Z3099,(R Z6562 u92 92)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u87 87) 88) u96 96),(R u49 Z2526 49),(R u48 (R u32 Z3283 32) 48),Z7079⟩,⟨(R u86 Z1563 86),(R u113 Z2714 113),Z3794,Z7420⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7732,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1994,Z2970,(R (R Z5179 u14 14) u78 78)⟩,⟨Z970,(R u43 Z2245 43),Z3173,Z6779⟩,⟨Z1312,(R u49 Z2576 49),Z3353,Z7196⟩,⟨Z1774,Z2768,Z3854,(R Z7448 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7487,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1856,Z2819,Z3886⟩,⟨⟨(R u79 Z341 79),Z7777,(R u79 Z341 79),(R u79 Z341 79)⟩,Z2055,Z2997,Z6134⟩,⟨(R u88 Z1016 88),(R u109 Z2324 109),(R Z3232 u47 47),Z6849⟩,⟨Z1343,Z2650,Z3614,(R Z7255 u92 92)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7586,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1884,(R Z2865 u24 24),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R u76 Z500 76),Z7826,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u45 (R u43 Z2103 43) 45),Z3065,Z6434⟩,⟨(R u88 (R u86 Z1133 86) 88),(R u49 Z2491 49),(R u32 Z3268 32),Z6990⟩,⟨(R u32 Z1420 32),Z2672,Z3722,Z7402⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7631,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1961,(R u49 Z2902 49),(R (R Z5129 u14 14) u78 78)⟩,⟨Z883,(R u43 Z2212 43),(R Z3103 u92 92),Z6598⟩,⟨Z1284,(R u49 Z2532 49),Z3295,Z7098⟩,⟨(R u32 (R u16 Z1637 16) 32),(R u113 Z2725 113),Z3810,Z7435⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7738 u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z2020 u47 47),Z2975,(R (R Z5192 u14 14) u78 78)⟩,⟨(R (R Z983 u81 81) u87 87),(R u107 Z2270 107),Z3185,Z6784⟩,⟨Z1316,(R u49 Z2591 49),Z3373,Z7209⟩,⟨(R Z1780 u97 97),(R u86 Z2773 86),Z3861,Z7454⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z7526 u92 92),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1867,(R Z2837 u87 87),(R (R (R (R Z4759 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R u1 Z420 1),Z7782,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u48 Z2063 48),(R u107 Z3028 107),(R Z6310 u92 92)⟩,⟨Z1025,(R (R u109 Z2328 109) u111 111),Z3241,Z6853⟩,⟨(R Z1355 u92 92),Z2654,Z3620,Z7277⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7597 u31 31),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1888,Z2872,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),Z7850,(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92)⟩,Z2155,Z3075,(R Z6494 u92 92)⟩,⟨(R u88 (R u86 Z1137 86) 88),(R u113 Z2508 113),(R u48 Z3272 48),Z7003⟩,⟨(R u32 Z1431 32),Z2677,Z3759,Z7410⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z7695 u92 92),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1981,Z2942,(R (R Z5135 u14 14) u78 78)⟩,⟨(R Z907 u17 17),(R u107 Z2226 107),(R u45 (R u29 Z3121 29) 45),Z6722⟩,⟨(R Z1304 u81 81),(R u113 Z2552 113),(R (R Z3315 u96 96) u112 112),Z7140⟩,⟨Z1731,(R Z2756 u22 22),Z3817,Z7439⟩⟩,⟨⟨⟨Z247,(R (R Z7744 u31 31) u92 92),Z247,Z247⟩,Z2032,Z2983,Z5794⟩,⟨(R (R Z988 u81 81) u87 87),(R u107 (R u76 Z2277 76) 107),Z3197,(R Z6796 u92 92)⟩,⟨Z1320,(R u113 Z2605 113),Z3382,Z7221⟩,⟨(R u43 Z1789 43),Z2777,Z3868,Z7458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7533,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1875,Z2841,(R (R (R (R Z4764 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R u65 Z449 65),Z7787,(R u65 Z449 65),(R u65 Z449 65)⟩,Z2081,(R u107 Z3037 107),Z6366⟩,⟨(R u88 Z1034 88),(R u45 Z2335 45),Z3255,Z6869⟩,⟨Z1397,Z2663,Z3641,Z7284⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7602,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u109 Z1924 109),(R u88 Z2876 88),(R (R Z4901 u8 8) u72 72)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),Z2177,Z3083,Z6526⟩,⟨(R u23 Z1161 23),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u32 Z3277 32),Z7068⟩,⟨Z1519,(R u49 Z2682 49),Z3763,Z7416⟩⟩,⟨⟨⟨(R u76 Z187 76),Z7704,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1990,Z2959,(R (R Z5166 u14 14) u78 78)⟩,⟨(R Z933 u81 81),(R u107 Z2233 107),(R u109 Z3143 109),Z6751⟩,⟨Z1308,(R u113 Z2557 113),Z3322,Z7169⟩,⟨Z1768,(R Z2760 u22 22),Z3830,Z7443⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R Z7757 u92 92),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,(R Z2043 u111 111),Z2987,Z5872⟩,⟨Z993,(R u45 Z2309 45),Z3203,Z6805⟩,⟨Z1324,(R u113 Z2616 113),Z3493,Z7226⟩,⟨(R u107 Z1827 107),Z2795,Z3878,(R Z7466 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7480,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1849,Z2815,Z3883⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z7772 u31 31),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u48 Z2051 48),Z2993,Z6050⟩,⟨Z1004,(R u109 Z2317 109),Z3209,(R Z6842 u92 92)⟩,⟨Z1340,Z2646,Z3589,(R Z7248 u92 92)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7553,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1880,Z2852,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u76 Z488 76),Z7795,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z2100 u72 72) u112 112),Z3052,Z6422⟩,⟨(R u88 (R u86 Z1124 86) 88),(R u48 (R u16 Z2455 16) 48),Z3264,Z6944⟩,⟨(R u32 Z1414 32),Z2669,Z3710,Z7398⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7622,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1955,(R u88 Z2886 88),(R (R Z5115 u14 14) u78 78)⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),Z2203,(R Z3100 u92 92),(R Z6566 u92 92)⟩,⟨(R u29 Z1255 29),(R u49 Z2527 49),(R u48 (R u32 Z3284 32) 48),Z7081⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R u113 Z2718 113),Z3795,Z7421⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7735 u92 92),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1995,Z2971,(R (R Z5180 u14 14) u78 78)⟩,⟨Z971,(R u48 (R u43 Z2247 43) 48),Z3176,Z6780⟩,⟨Z1313,(R u49 Z2579 49),Z3357,Z7200⟩,⟨Z1775,(R u86 Z2769 86),Z3858,(R Z7450 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7488,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1858,Z2821,(R (R (R (R Z4752 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R u79 Z344 79),Z7778,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u48 Z2057 48),(R u43 Z3005 43),Z6182⟩,⟨Z1018,(R u109 Z2325 109),(R (R Z3234 u31 31) u47 47),Z6850⟩,⟨Z1352,Z2651,Z3616,Z7263⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7588 u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1885,Z2867,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R u76 Z501 76),Z7831,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u109 (R u107 Z2129 107) 109),Z3067,Z6438⟩,⟨(R u88 (R u86 Z1134 86) 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3269,(R (R Z6993 u31 31) u92 92)⟩,⟨Z1422,Z2674,Z3737,Z7405⟩⟩,⟨⟨⟨Z141,(R Z7688 u92 92),Z141,Z141⟩,Z1962,(R u113 Z2924 113),(R (R Z5130 u14 14) u78 78)⟩,⟨(R (R Z904 u17 17) u22 22),(R u43 Z2213 43),(R Z3104 u92 92),Z6686⟩,⟨Z1296,(R u113 Z2549 113),Z3301,(R Z7128 u92 92)⟩,⟨(R u32 (R u16 Z1641 16) 32),Z2731,Z3811,(R Z7436 u31 31)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7739 u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z2021 u47 47),Z2976,Z5360⟩,⟨(R (R Z984 u81 81) u87 87),(R u107 Z2271 107),Z3188,Z6788⟩,⟨Z1317,(R u113 Z2602 113),Z3375,Z7212⟩,⟨(R Z1781 u97 97),Z2774,Z3863,Z7455⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7530 u92 92),Z35,Z35⟩,Z1869,(R Z2838 u87 87),(R (R (R (R Z4760 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R u1 Z423 1),Z7783,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u48 Z2066 48),(R u107 Z3031 107),Z6326⟩,⟨(R u88 Z1027 88),(R u48 (R u45 Z2330 45) 48),Z3244,Z6854⟩,⟨(R Z1359 u92 92),Z2659,Z3632,Z7280⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7599,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1889,(R u88 Z2873 88),(R (R Z4898 u8 8) u72 72)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z2169,Z3077,Z6506⟩,⟨(R u86 Z1138 86),(R u113 Z2511 113),(R u32 Z3273 32),Z7004⟩,⟨(R u29 Z1471 29),Z2678,Z3760,Z7412⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z7696 u92 92),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1982,Z2946,(R (R Z5136 u14 14) u78 78)⟩,⟨(R (R Z908 u17 17) u22 22),(R u107 Z2228 107),(R u109 Z3134 109),Z6725⟩,⟨(R (R Z1305 u81 81) u93 93),(R u113 Z2553 113),(R (R Z3316 u96 96) u112 112),Z7141⟩,⟨Z1742,(R Z2757 u22 22),Z3818,Z7440⟩⟩,⟨⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R (R Z7746 u31 31) u92 92),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,Z2035,Z2984,Z5869⟩,⟨Z989,(R u107 (R u76 Z2278 76) 107),Z3199,Z6797⟩,⟨Z1321,(R u113 Z2612 113),Z3417,Z7222⟩,⟨(R u107 Z1815 107),(R u86 Z2778 86),Z3874,Z7459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7534,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1876,Z2842,(R (R (R (R Z4765 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R Z455 u75 75),Z7788,(R Z455 u75 75),(R Z455 u75 75)⟩,Z2087,(R u107 Z3041 107),Z6406⟩,⟨(R Z1039 u92 92),(R u45 Z2337 45),(R Z3258 u111 111),Z6870⟩,⟨Z1399,Z2664,Z3654,Z7286⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7604,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u109 Z1925 109),(R u88 Z2879 88),(R (R Z5084 u14 14) u78 78)⟩,⟨(R u109 (R u79 Z657 79) 109),Z2178,Z3089,(R Z6546 u92 92)⟩,⟨(R u23 Z1164 23),(R u49 Z2523 49),(R u48 (R u32 Z3280 32) 48),Z7069⟩,⟨(R u32 (R u29 Z1520 29) 32),(R u49 Z2688 49),Z3764,Z7417⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z7706 u31 31),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1991,Z2962,(R (R Z5168 u14 14) u78 78)⟩,⟨Z936,(R u107 Z2238 107),(R u109 Z3145 109),Z6755⟩,⟨Z1309,(R u113 Z2558 113),Z3326,Z7191⟩,⟨Z1769,Z2762,Z3843,(R Z7444 u92 92)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z7762 u92 92),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R Z2044 u111 111),Z2988,Z5978⟩,⟨Z997,(R (R u45 Z2312 45) u47 47),Z3205,Z6809⟩,⟨Z1325,(R u113 Z2617 113),Z3495,(R Z7238 u92 92)⟩,⟨(R u107 Z1828 107),(R u23 Z2796 23),Z3879,Z7471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7482,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1850,Z2816,Z3884⟩,⟨⟨Z300,(R Z7775 u31 31),Z300,Z300⟩,Z2052,Z2994,Z6058⟩,⟨Z1005,(R u109 Z2322 109),Z3210,(R Z6843 u92 92)⟩,⟨Z1341,Z2648,Z3595,(R (R Z7249 u31 31) u92 92)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7563,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1881,Z2854,(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R u76 Z489 76),Z7796,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z2101 u72 72) u112 112),Z3056,Z6426⟩,⟨(R u88 (R u86 Z1125 86) 88),(R u48 (R Z2456 u47 47) 48),Z3265,Z6950⟩,⟨Z1417,Z2670,Z3713,Z7400⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7627,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1956,Z2887,(R (R Z5119 u14 14) u78 78)⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),Z2204,(R Z3101 u92 92),Z6574⟩,⟨(R Z1278 u17 17),(R u49 Z2528 49),Z3291,Z7086⟩,⟨(R u79 Z1617 79),(R u113 Z2719 113),Z3799,Z7422⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7736 u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1996,Z2972,(R (R Z5187 u14 14) u78 78)⟩,⟨Z972,(R u48 (R u43 Z2248 43) 48),Z3181,Z6782⟩,⟨Z1314,(R u49 Z2588 49),Z3359,Z7201⟩,⟨(R Z1778 u97 97),Z2771,Z3859,(R Z7451 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7492,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1862,(R Z2835 u87 87),(R (R (R (R Z4755 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z7779,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u48 Z2060 48),(R u43 Z3009 43),Z6298⟩,⟨(R u88 Z1021 88),(R u109 Z2326 109),(R (R Z3235 u31 31) u47 47),Z6851⟩,⟨Z1353,Z2652,Z3618,Z7264⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7589 u31 31) u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1886,Z2869,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R Z510 u78 78),Z7837,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u109 (R u107 Z2140 107) 109),Z3068,Z6442⟩,⟨(R u88 (R u86 Z1135 86) 88),(R u113 Z2506 113),(R u48 Z3270 48),(R Z6999 u92 92)⟩,⟨(R u32 Z1424 32),Z2675,Z3756,Z7406⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z7689 u31 31) u92 92),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,Z1970,(R u113 Z2928 113),(R (R Z5132 u14 14) u78 78)⟩,⟨(R (R Z905 u17 17) u22 22),(R u43 Z2222 43),(R u45 Z3108 45),Z6698⟩,⟨(R (R Z1301 u81 81) u93 93),(R u113 Z2550 113),(R (R Z3313 u96 96) u112 112),(R Z7136 u92 92)⟩,⟨(R u32 (R u16 Z1644 16) 32),Z2734,Z3813,Z7437⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7740 u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,Z2023,Z2978,Z5415⟩,⟨(R (R Z985 u81 81) u87 87),(R u107 (R u76 Z2272 76) 107),Z3191,Z6790⟩,⟨Z1318,(R u113 Z2603 113),Z3378,Z7214⟩,⟨(R Z1782 u97 97),(R u86 Z2775 86),Z3864,Z7456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7531 u31 31),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1870,(R Z2839 u87 87),(R (R (R (R Z4761 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨(R u65 Z437 65),Z7784,(R u65 Z437 65),(R u65 Z437 65)⟩,Z2076,(R u107 Z3033 107),Z6342⟩,⟨(R u88 Z1028 88),(R u48 (R u45 Z2331 45) 48),Z3246,Z6855⟩,⟨Z1360,Z2660,Z3635,Z7281⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7600,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u45 Z1892 45),Z2874,(R (R Z4899 u8 8) u72 72)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),Z2175,Z3078,Z6510⟩,⟨(R u86 Z1146 86),(R u113 Z2512 113),(R u48 (R u32 Z3274 32) 48),Z7005⟩,⟨(R (R u29 Z1489 29) u31 31),Z2679,Z3761,(R Z7413 u92 92)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z7702,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1985,Z2947,(R (R Z5157 u14 14) u78 78)⟩,⟨(R u86 Z920 86),(R u107 Z2229 107),(R u109 Z3137 109),Z6739⟩,⟨(R (R Z1306 u81 81) u93 93),(R u113 Z2554 113),Z3318,Z7142⟩,⟨(R Z1754 u33 33),(R Z2758 u22 22),Z3823,Z7441⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z7747 u31 31) u92 92),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,Z2038,Z2985,Z5870⟩,⟨Z991,(R u45 Z2300 45),Z3200,Z6800⟩,⟨Z1322,(R u113 Z2613 113),Z3488,Z7223⟩,⟨(R u107 Z1818 107),(R u86 Z2780 86),Z3875,Z7460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7535,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1877,Z2843,(R (R (R (R Z4766 u8 8) u14 14) u72 72) u78 78)⟩,⟨⟨Z459,Z7790,Z459,Z459⟩,(R Z2096 u112 112),(R u107 Z3042 107),(R Z6410 u92 92)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R u109 Z2360 109),(R Z3260 u111 111),Z6871⟩,⟨(R (R Z1409 u75 75) u92 92),Z2665,Z3680,Z7287⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7617,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u109 Z1930 109),(R u88 Z2882 88),(R (R Z5085 u14 14) u78 78)⟩,⟨(R u109 (R u79 Z659 79) 109),Z2195,Z3092,(R Z6550 u92 92)⟩,⟨(R u23 Z1167 23),(R u49 Z2524 49),(R u48 Z3281 48),Z7071⟩,⟨(R u32 (R u29 Z1523 29) 32),(R u49 Z2694 49),Z3765,Z7418⟩⟩,⟨⟨⟨Z194,Z7728,Z194,Z194⟩,Z1992,Z2965,(R (R Z5169 u14 14) u78 78)⟩,⟨(R u23 Z941 23),(R (R u107 (R Z2241 u75 75) 107) u111 111),Z3158,Z6758⟩,⟨Z1310,Z2574,Z3328,(R Z7192 u92 92)⟩,⟨Z1770,Z2763,Z3845,(R (R Z7445 u31 31) u92 92)⟩⟩,⟨⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R Z7765 u92 92),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,(R Z2048 u111 111),Z2989,Z5994⟩,⟨Z998,(R u109 Z2314 109),Z3206,Z6812⟩,⟨Z1326,Z2626,Z3496,Z7239⟩,⟨(R u107 Z1830 107),(R u23 Z2797 23),Z3880,Z7476⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15072 ok15072)
