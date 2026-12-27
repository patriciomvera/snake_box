import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s35438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050817) (lf 936856480001851440) (lf 57349)) (node (lf 8486322021408760414342) (lf 954870335600754742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 7822320299542938452008) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 7674593206973476683784) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001391241) (lf 3440961) (lf 1153052360450097232) (lf 92919001391241)) (node (lf 16040419471) (lf 1134990678645768216) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125265038) (lf 9297996782744185028662) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501005) (lf 103358119936012) (lf 8389501005) (lf 8389501005))) (node (node (lf 14295441557) (lf 3252619) (lf 14295441557) (lf 14295441557)) (node (lf 34638576115755) (lf 927853683088670796) (lf 34638576115755) (lf 34638576115755)) (node (lf 679959) (lf 8265069196502723313736) (lf 679959) (lf 679959)) (node (lf 132507057856721) (lf 846770199171924010) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14832378005) (lf 819744752982736926) (lf 14832378005) (lf 14832378005)) (node (lf 35738356260921) (lf 7084306415907579953182) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321749) (lf 140752454975524) (lf 6510321749) (lf 6510321749)) (node (lf 8389615675) (lf 1153022670682914852) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8707709977384637136946) (lf 1597587)) (node (lf 57728185999397) (lf 900827140743299136) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 109963645616186) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 8560136001704948105224) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3375437) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 837761899331797032) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858316945) (lf 7527136375461634375738) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826572574827) (lf 882808885621522444) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282224791) (lf 107212584542232) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150620029098) (lf 86871619387416) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826967) (lf 9298113889528636407886) (lf 1826967) (lf 1826967)) (node (lf 68727329415253) (lf 1062950677867495480) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88521357582479) (lf 11274838056) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197728417) (lf 9297978755151535980574) (lf 141300197728417) (lf 141300197728417)) (node (lf 794719) (lf 122607894986800) (lf 794719) (lf 794719)) (node (lf 14020088513050675216444) (lf 140748628820006) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 8560172059089269456956) (lf 2617319431)) (node (lf 1044936279962468488) (lf 1144024269602144328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162629) (lf 112163608428616) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 81367081844748) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480971) (lf 3359067) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957927) (lf 16107307120) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353681) (lf 9298086856935755857978) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 140753326931980) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094462601) (lf 107214598701110) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244535) (lf 131951596797976) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272265) (lf 122604673695752) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 140751448309840) (lf 8523800631) (lf 8523800631))) (node (node (lf 12953329817) (lf 12886237248) (lf 12953329817) (lf 12953329817)) (node (lf 55531042054213) (lf 7527172388865490616350) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345441441) (lf 140750105501756) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445872513900345000124) (lf 140748897255466) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9740205152082650513412) (lf 3162419) (lf 8560226103384309628990) (lf 9740205152082650513412)) (node (lf 7315218445) (lf 1144037463741677664) (lf 7315218445) (lf 7315218445)) (node (lf 1062970472097464516) (lf 138552290541646) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846266603) (lf 936838887815544844) (lf 16846266603) (lf 16846266603))) (node (node (lf 1204243) (lf 3342691) (lf 1204243) (lf 1204243)) (node (lf 1405154423445192728) (lf 1008908580776837178) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 102762974726248130400632900) (lf 9371864829330008408128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 1153051256911921172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959676955) (lf 13087473688) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117047) (lf 9298059816646293913624) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827037) (lf 103364831109180) (lf 1827037) (lf 1827037)) (node (lf 16443580601) (lf 7010528450110397169700) (lf 16443580601) (lf 16443580601))) (node (node (lf 125355601207458) (lf 15033983072) (lf 125355601207458) (lf 125355601207458)) (node (lf 8412670172895966150788) (lf 109962437656616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887)) (node (lf 140204310388927) (lf 855785088431358000) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1138821) (lf 17248952545) (lf 140750642249776) (lf 1138821)) (node (lf 22542605918217) (lf 1135014320695902262) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 9372080988917983051816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 6936741458422261956616) (lf 15638241477) (lf 15638241477))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 104465014505614) (lf 819742003264143390) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750412365) (lf 7527172402059630149686) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 127550328537100) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 954876380364570702) (lf 105016045559979) (lf 105016045559979)) (node (lf 974871) (lf 8855446071655795523656) (lf 974871) (lf 974871)) (node (lf 1153054011731837160) (lf 101165807632432) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 120957017735316) (lf 878307491057238046) (lf 120957017735316) (lf 120957017735316)) (node (lf 11806208975238779568176) (lf 105563719991326) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389369941) (lf 1044957720237375526) (lf 8389369941) (lf 8389369941)) (node (lf 16980599019) (lf 8707709969688055742500) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 8707709980683172020280) (lf 1409359877)) (node (lf 57727649128457) (lf 1080971125838446656) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214667) (lf 123157785346106) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 7674701293364533772296) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794827) (lf 3408207) (lf 43432789794827) (lf 43432789794827)) (node (lf 837769598262853778) (lf 1008898685172187176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353743) (lf 8855301948771138011194) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438324303) (lf 1071960072789655564) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 31337759285257) (lf 107214866432035) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 9371657641756916432920) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 9372026966613175435342) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549875) (lf 1044938478381236284) (lf 16980549875) (lf 16980549875))) (node (node (lf 8191210140627843104910) (lf 900827139132686376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1153027620231151776) (lf 7822257243650597011486) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843423) (lf 122608297689136) (lf 1843423) (lf 1843423)) (node (lf 141304224768189) (lf 1153024869840420902) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 8560226102284798001212) (lf 11208302727)) (node (lf 15772115115) (lf 1080976073842098252) (lf 15772115115) (lf 15772115115)) (node (lf 100344827939109294114947140) (lf 131954818023496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145189) (lf 93469226123276) (lf 16175145189) (lf 16175145189))) (node (node (lf 13892706439) (lf 3318163) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 864791193677463606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906966672) (lf 8855446063959214129210) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773452495) (lf 1062927584633159694) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101715631349897) (lf 107215269789760) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956087) (lf 9297978751853001097240) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564270233) (lf 116009885581324) (lf 14564270233) (lf 14564270233)) (node (lf 2023655) (lf 1071986464424575084) (lf 2023655) (lf 2023655))) (node (node (lf 15101075617) (lf 13423108168) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 8855355976573503766558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 140752455336016) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2089087) (lf 7231970447087142141994) (lf 2089087) (lf 2089087)))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 1153049060707205182) (lf 84122371432583)) (node (lf 4094042125) (lf 1144046259834699888) (lf 4094042125) (lf 4094042125)) (node (lf 61028331806735) (lf 138552693194836) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 91262686642188) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403111059) (lf 3309929) (lf 10403111059) (lf 10403111059)) (node (lf 101717107875993) (lf 900825488254632000) (lf 101717107875993) (lf 101717107875993)) (node (lf 134704470204565) (lf 9371900858127027437632) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992464) (lf 828752502127525924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269907) (lf 900827138058944536) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 9298077831044803428376) (lf 12819325111) (lf 12819325111)) (node (lf 1810587) (lf 122608701145156) (lf 1810587) (lf 1810587)) (node (lf 17248755897) (lf 828752495148138532) (lf 17248755897) (lf 17248755897))) (node (node (lf 10846928731713944436742) (lf 16107724912) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6912860231) (lf 123156577386536) (lf 6912860231) (lf 6912860231)) (node (lf 1925315) (lf 1044923083607834632) (lf 1925315) (lf 1925315)) (node (lf 9445881518900173848766) (lf 140749836845104) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1138823) (lf 9482770506746634698944) (lf 140751447654448) (lf 1138823)) (node (lf 57727649128487) (lf 918841538850160698) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455598217) (lf 112162400469046) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 936823494652854280) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399558) (lf 3260741) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130854635749518) (lf 918821195066474526) (lf 130854635749518) (lf 130854635749518)) (node (lf 62128917192783) (lf 8265060179407863906358) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 17180262412) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691241495) (lf 3506557) (lf 3691241495) (lf 3691241495)) (node (lf 103916399583387) (lf 1144027564714475598) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777863) (lf 8265069198701746569292) (lf 1777863) (lf 1777863)) (node (lf 1153054011597586640) (lf 114359947362352) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 120958896832660) (lf 954870333990141982) (lf 120958896832660) (lf 120958896832660)) (node (lf 1441187619047669808) (lf 116558836432926) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 950360687853895722) (lf 16980386013) (lf 16980386013)) (node (lf 17114816699) (lf 1153025969217847332) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 8781532985775163473976) (lf 10000343173)) (node (lf 128104447402149) (lf 918844288233209928) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 109964048269376) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243913) (lf 8707800026287440527368) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731956875) (lf 3391829) (lf 9731956875) (lf 9731956875)) (node (lf 34638441930803) (lf 12214992950) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579145) (lf 8265042167208377647162) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 1062953972912341004) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028832560988180) (lf 89620802043934) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389107771) (lf 100065759117336) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 9372026969911710318676) (lf 5973385241) (lf 5973385241)) (node (lf 16980549845) (lf 1044939577892864062) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805829777) (lf 1144021519011135528) (lf 10805829777) (lf 10805829777)) (node (lf 565315) (lf 9371783745845017919518) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 17181597744) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 828755793683021866) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 8781695117560772362300) (lf 11208417415)) (node (lf 4094042155) (lf 1135020366734786638) (lf 4094042155) (lf 4094042155)) (node (lf 130305886871749) (lf 116561923440716) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 129753110380556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697059465) (lf 3473761) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 1008906381753581622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942163) (lf 9372026955618059157562) (lf 942163) (lf 942163)) (node (lf 9372026984762366017742) (lf 765693303735009300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7969714099905612644488) (lf 123158389719136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705567) (lf 7822257240352062128152) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 116011093688332) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 6789149506826970382372) (lf 17114783975) (lf 17114783975))) (node (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 9298167906335885885470) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 140753462091886) (lf 942183) (lf 942183)) (node (lf 14093884496544365527102) (lf 9002857878166480322602) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 110511187370119) (lf 3326265) (lf 8707800059272789360708) (lf 110511187370119)) (node (lf 7315365925) (lf 756688309945958424) (lf 7315365925) (lf 7315365925)) (node (lf 100949364644900102929465414) (lf 139653010145376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 855777391849848844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46730922074131) (lf 3211631) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526441) (lf 1080969473349779520) (lf 12953526441) (lf 12953526441)) (node (lf 9002984002601856041108) (lf 9298239982621621616704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312604388730732592) (lf 936838893184614436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671579275) (lf 1080971123154092056) (lf 10671579275) (lf 10671579275)) (node (lf 17114325179) (lf 9298113859841822457880) (lf 17114325179) (lf 17114325179)) (node (lf 1728715) (lf 950352990869733412) (lf 1728715) (lf 1728715)) (node (lf 1153056760913395896) (lf 936838887815643172) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10847144912192639614982) (lf 17046986878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512007) (lf 8264961092519480180776) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 6936714436824497684488) (lf 1597603) (lf 1597603)) (node (lf 141304359002337) (lf 1044938474622779440) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1071986461069115440) (lf 1204363)) (node (lf 31339370061861) (lf 1008913531397734458) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 131953610063926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 7674647250169005228040) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3457353) (lf 5033287691) (lf 5033287691)) (node (lf 62126769446953) (lf 1134993977180651550) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 9298113876334496874550) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135039063399416012) (lf 936849882931986444) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 12282175639) (lf 3441023) (lf 12282175639) (lf 12282175639)) (node (lf 138001528610987) (lf 1144037460319125600) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023635) (lf 9298167931624653324364) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 17181179952) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399830) (lf 1135014319085289502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744829) (lf 139648580960286) (lf 141300197744829) (lf 141300197744829)) (node (lf 1810645) (lf 1044951123436044330) (lf 1810645) (lf 1810645)) (node (lf 2072701) (lf 1153051257985663012) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 7674701321951836094524) (lf 13221666949)) (node (lf 128104447385737) (lf 1080973869248479267) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 123158187999296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282128667113555558440) (lf 1153051256106614792) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113809185431687) (lf 3539285) (lf 113809185431687) (lf 113809185431687)) (node (lf 93694038668630720082395158) (lf 13691387980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579089) (lf 8265060181606887161914) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192058063) (lf 1062963868517138444) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84122774184073) (lf 1179683) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091067) (lf 112160387203096) (lf 16980091067) (lf 16980091067)) (node (lf 15101272277) (lf 9372081019704308629600) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 1062957274937262148) (lf 2023543) (lf 2023543))) (node (node (lf 123705863954585) (lf 13087719478) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663171) (lf 8265006123018195828766) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1044957721445335096) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527037) (lf 936842186350526506) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 22541666164741) (lf 3309863) (lf 1153051259596275772) (lf 22541666164741)) (node (lf 2885984269) (lf 1144030866671910996) (lf 2885984269) (lf 2885984269)) (node (lf 8707854109071898132676) (lf 139651667968076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638012073) (lf 828752495148040204) (lf 15638012073) (lf 15638012073))) (node (node (lf 114358941237384) (lf 3162467) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953558553) (lf 864793392700719162) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990867) (lf 8855337980866691924032) (lf 1990867) (lf 1990867)) (node (lf 62129856946225) (lf 8707709960891962720276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7969822190145161560200) (lf 878288798956634136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575611) (lf 7822284261949826400280) (lf 12953575611) (lf 12953575611)) (node (lf 1007691) (lf 17181696012) (lf 1007691) (lf 1007691)) (node (lf 17249001705) (lf 765702099828031524) (lf 17249001705) (lf 17249001705))) (node (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 9372080983420424912926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 846751500762972168) (lf 1990885) (lf 1990885)) (node (lf 141304358985967) (lf 1153051258388316202) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 110510650499205) (lf 3277119) (lf 8781695128555888640080) (lf 110510650499205)) (node (lf 11476983951) (lf 864774701003046936) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967755) (lf 7084387493895012302902) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930637) (lf 1062942977795899404) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243039678253408260) (lf 3482023) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1531963) (lf 954873081829687368) (lf 1531963) (lf 1531963)) (node (lf 974937) (lf 8265060189303468556360) (lf 974937) (lf 974937)) (node (lf 141303419363561) (lf 91270202916902) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805797013) (lf 10603487262) (lf 10805797013) (lf 10805797013)) (node (lf 140200551833759) (lf 9298239960631389061144) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 950362886474530852) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 8707664933691781955620) (lf 2056315) (lf 2056315))) (node (node (lf 100616656707719) (lf 878307492667850806) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 9371783751342576058408) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349)) (node (lf 141304358904033) (lf 140750105313328) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 90119) (lf 141304224686305) (lf 1044942872669356080) (lf 90119)) (node (lf 1384489) (lf 1008913531129298998) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 9298086847040151207976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3473729) (lf 8781713156148537688168) (lf 110511187435657)) (node (lf 16040583335) (lf 1143997877900525592) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092016033906830) (lf 9371783759039157452854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630988) (lf 104457765781516) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117108257235077) (lf 3449251) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558541550665754) (lf 1008918476381487180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778263) (lf 8855365006862502707272) (lf 778263) (lf 778263)) (node (lf 141303419347153) (lf 936842191719497770) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832607393) (lf 878301993499017246) (lf 14832607393) (lf 14832607393)) (node (lf 35738356260913) (lf 8264898036627138740254) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321741) (lf 950352991003951142) (lf 6510321741) (lf 6510321741)) (node (lf 8523833403) (lf 7231970443788607258660) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 8707718984583891894322) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 918841539252813888) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 112162668904506) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 8707709954294892953608) (lf 15638257863) (lf 15638257863))) (node (node (lf 909820593553129611) (lf 3391821) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11289920815357025861650) (lf 864783497096069160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573321) (lf 7600923351756606799930) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856929871) (lf 936852081955274764) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282159239) (lf 107212987195422) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 7084261376612771282968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023623) (lf 9371900865823608832078) (lf 2023623) (lf 2023623)) (node (lf 68727329300565) (lf 855787294031331388) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 105014031999119) (lf 878301994170105896) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197695649) (lf 9371765731446508404766) (lf 141300197695649) (lf 141300197695649)) (node (lf 778319) (lf 116011093688368) (lf 778319) (lf 778319)) (node (lf 14020088513050138345532) (lf 8560118003799113007142) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 8707746011679214305340) (lf 2617368583)) (node (lf 1044936279962452104) (lf 927853686511222860) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535388872717) (lf 113263120072776) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 846758097832804364) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124955787) (lf 3391835) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717107957911) (lf 16912613500) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906966728) (lf 8265096210403906191418) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773485263) (lf 140753461166092) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520954912905) (lf 102264245534755) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244511) (lf 138548666662936) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843417) (lf 1004403881100640264) (lf 1843417) (lf 1843417)) (node (lf 7986798647) (lf 1062977066146562152) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100813465) (lf 12885450816) (lf 15100813465) (lf 15100813465)) (node (lf 55531042086981) (lf 7822320294045380313118) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345375905) (lf 140751649865788) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445872513899808129212) (lf 8707664936990316838954) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 79791760605869319544422404) (lf 3195187) (lf 8707800055974254477374) (lf 79791760605869319544422404)) (node (lf 4094042149) (lf 1135039058432458864) (lf 4094042149) (lf 4094042149)) (node (lf 1062970472298815684) (lf 139651802185806) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906726091) (lf 1044925280483049484) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 3178857) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719529) (lf 1080966174814896186) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762089264516544363790356) (lf 7822347334334842257472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 747687708834709540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3959644179) (lf 878301993096364056) (lf 3959644179) (lf 3959644179)) (node (lf 12953575583) (lf 7600977376260437671960) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 116011094507580) (lf 1810643) (lf 1810643)) (node (lf 16443449529) (lf 8707628904894762926116) (lf 16443449529) (lf 16443449529))) (node (node (lf 1026913085091496068) (lf 16107044899) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 112161460944936) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 7674512142180183867400) (lf 1892547) (lf 1892547)) (node (lf 9445881521099734106334) (lf 936849882931986480) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204357) (lf 17248952513) (lf 1044949469739221040) (lf 1204357)) (node (lf 57727112241189) (lf 1144021519950659638) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 102266795671606) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 7674611221371986198536) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130854635782310) (lf 837756401773658142) (lf 130854635782310) (lf 130854635782310)) (node (lf 62127843434573) (lf 7822320307239519846454) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 129749620228108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3391869) (lf 2080579607) (lf 2080579607)) (node (lf 138001528627387) (lf 1008919575893114958) (lf 138001528627387) (lf 138001528627387)) (node (lf 103367511432038938879508502) (lf 9371954905720602493000) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587536) (lf 103364830920752) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 990895282853200020) (lf 900809546275553310) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 11806208975238779568176) (lf 109961766567966) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389369933) (lf 116009885630506) (lf 8389369933) (lf 8389369933)) (node (lf 16980598971) (lf 1153024869706203172) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 1153024871048380472) (lf 4630585349)) (node (lf 57728185999369) (lf 1135014321366990912) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 131953878499386) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 8560145008904202862600) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794823) (lf 3440975) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089971177395601554) (lf 1080956279210246184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573265) (lf 9298023806540972556346) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826438291535) (lf 1098981670956531724) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 48932092846101) (lf 139651063988259) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 92369177608216) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 9372081009808703979598) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 1062952876890751036) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140627843072142) (lf 918841537642201128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027620231119008) (lf 8264979101420431556638) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1827023) (lf 127558314950704) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 1153025969352065062) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 8707800054874742849596) (lf 13355786375)) (node (lf 15771984011) (lf 1135019269370642508) (lf 15771984011) (lf 15771984011)) (node (lf 100344237589254090412032012) (lf 138551887888456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 10737811468) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892837519) (lf 3375457) (lf 13892837519) (lf 13892837519)) (node (lf 9076653869361651925158) (lf 918834389206007862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906933904) (lf 9298167921729048674362) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718439) (lf 8707709957593427836942) (lf 17114718439) (lf 17114718439))) (node (node (lf 119307817394313) (lf 109962102702152) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956063) (lf 7084387477402337886232) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777817) (lf 122606955347980) (lf 1777817) (lf 1777817)) (node (lf 2023607) (lf 140753327358060) (lf 2023607) (lf 2023607))) (node (node (lf 106113677861009) (lf 13423370312) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747322053) (lf 9298077834343338311710) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005126304) (lf 140753059340392) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 69827243663423) (lf 7674692304856976687146) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 92918464454791) (lf 3506487) (lf 1153051259730493502) (lf 92918464454791)) (node (lf 7315365937) (lf 1144052854756982908) (lf 7315365937) (lf 7315365937)) (node (lf 43435743043599) (lf 139652204838996) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 93461709930508) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3342697) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 918839886764146752) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 8855446067257749012544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992432) (lf 846766900637040676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269899) (lf 918841536568459288) (lf 1269899) (lf 1269899)) (node (lf 105015911309471) (lf 8265069170114444247064) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827019) (lf 129756533358700) (lf 1827019) (lf 1827019)) (node (lf 15638143161) (lf 846766893926055972) (lf 15638143161) (lf 15638143161))) (node (node (lf 10847144912192706764834) (lf 16912769148) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302181895) (lf 131952670539816) (lf 5302181895) (lf 5302181895)) (node (lf 1925283) (lf 1062937482117349384) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 855787287454646320) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1062977062656868400) (lf 1204359)) (node (lf 31338833174537) (lf 954865386523361338) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906181) (lf 113261912113206) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 1044909887320358920) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399556) (lf 3293509) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4362477609) (lf 927828394321231902) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 9298077847537477845046) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 1062947375842476044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 1080980468466057300) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023641) (lf 8855365009061525962828) (lf 2023641) (lf 2023641)) (node (lf 1990771) (lf 127554087092272) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 1008913529518686238) (lf 1302559) (lf 1302559)) (node (lf 1441187618913452080) (lf 123155906297886) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843421) (lf 950362886877184042) (lf 1843421) (lf 1843421)) (node (lf 16846315707) (lf 7674728330355460833316) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 8707800052675719594040) (lf 11074084997)) (node (lf 128104447402121) (lf 927851487487967304) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 112163071557696) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 8781587002582412951560) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431691) (lf 3424597) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772796967) (lf 12483428410) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724066449) (lf 8855337977568157040698) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192090831) (lf 140750239547404) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330573028832560988168) (lf 86871082819614) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389140541) (lf 102264782405656) (lf 8389140541) (lf 8389140541)) (node (lf 6510288969) (lf 9372081013107238862932) (lf 6510288969) (lf 6510288969)) (node (lf 16443547861) (lf 1062953976402378814) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953329823) (lf 12214255651) (lf 12953329823) (lf 12953329823)) (node (lf 614467) (lf 7379562407478526738462) (lf 614467) (lf 614467)) (node (lf 53332555800657) (lf 17181696048) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224719037) (lf 846770192460939306) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 1153049060572987452) (lf 13356032135)) (node (lf 3288686605) (lf 1008922877850550356) (lf 3288686605) (lf 3288686605)) (node (lf 130306155323589) (lf 123158993305676) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145161) (lf 17181179916) (lf 16175145161) (lf 16175145161))) (node (node (lf 114909770817679) (lf 3490145) (lf 114909770817679) (lf 114909770817679)) (node (lf 9076653868811560468630) (lf 1080963975791640630) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679955) (lf 7527172407557188288576) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 6936741465019331723284) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576596) (lf 131954482741360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672799) (lf 8264979098121896673304) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 122608163454988) (lf 680011) (lf 680011)) (node (lf 17114783927) (lf 6936723459416915230756) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 13825761358) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 9371954882630858309662) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 738665108095467528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884494345342271550) (lf 1153024870108856362) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 110512261111943) (lf 3359035) (lf 1153051260133146692) (lf 110512261111943)) (node (lf 7315169293) (lf 10201727000) (lf 7315169293) (lf 7315169293)) (node (lf 100948774286038799349235726) (lf 138554572243056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 882798990016725004) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526425) (lf 1135012668878323776) (lf 12953526425) (lf 12953526425)) (node (lf 9003002017000365523092) (lf 9372026958916594040896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 1044925284241702948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550660251) (lf 1135014318682636312) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 8855446045267516456984) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 116009482977316) (lf 2056403) (lf 2056403)) (node (lf 1108019664322756792) (lf 1044925280483147812) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12282306727) (lf 17046683715) (lf 12282306727) (lf 12282306727)) (node (lf 15503843527) (lf 7084387486198430908456) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 7010501413119470108680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249067249) (lf 1062952873400696880) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1335435) (lf 3260675) (lf 1099008059235991600) (lf 1335435)) (node (lf 26940786647049) (lf 1080971125435793466) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 138550679928886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 1153022668803866632) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403045515) (lf 3490121) (lf 10403045515) (lf 10403045515)) (node (lf 1369155863667154984) (lf 1144001176435408926) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 114912858317001) (lf 9298167919530025418806) (lf 114912858317001) (lf 114912858317001)) (node (lf 1135037413930598604) (lf 1062950674377408524) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671546515) (lf 3473791) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 1135039057157390448) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 9371954907919625748556) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 140749435043890) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399822) (lf 1144021518340046878) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197744801) (lf 6863008537417445982238) (lf 141300197744801) (lf 141300197744801)) (node (lf 16980353229) (lf 1062965521945559082) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366077) (lf 828753594659766310) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 8707718990081450033212) (lf 13221798021)) (node (lf 828755251310133384) (lf 1080973869248479299) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 131954281152576) (lf 1679437) (lf 1679437)) (node (lf 13282160193960348811304) (lf 78068546912268) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10671497359) (lf 3359063) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407855654) (lf 13825605710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353737) (lf 8855355991966666555450) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 1062977062656868364) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094462613) (lf 1335440) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123837) (lf 113259898847256) (lf 16980123837) (lf 16980123837)) (node (lf 14564368585) (lf 9372081028500401651824) (lf 14564368585) (lf 14564368585)) (node (lf 8523800691) (lf 140750643003460) (lf 8523800691) (lf 8523800691))) (node (node (lf 106113677910161) (lf 12483584058) (lf 106113677910161) (lf 106113677910161)) (node (lf 1613893) (lf 8855301933377975222302) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 1004407183125233724) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104127525053) (lf 1044928579018031146) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 40133852209157) (lf 3326247) (lf 1153052359107919932) (lf 40133852209157)) (node (lf 7315218469) (lf 1080987068958376032) (lf 7315218469) (lf 7315218469)) (node (lf 990906280989769924) (lf 116562057658446) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8855486620552901755048) (lf 846766893925957644) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114359947894926) (lf 3195235) (lf 114359947894926) (lf 114359947894926)) (node (lf 31339772715033) (lf 900822189719748666) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728659) (lf 8265060184905422045248) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 1153024868632461332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 878294296514854936) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 8265006119719660945432) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 950352989795991572) (lf 614427) (lf 614427)) (node (lf 17249001657) (lf 6567806592340562624548) (lf 17249001657) (lf 17249001657))) (node (node (lf 1466531) (lf 15033172003) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 100066832859176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 936823494652559368) (lf 1876163) (lf 1876163)) (node (lf 141304358953199) (lf 846774590507466800) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 8781713142954398154832) (lf 92919001325701)) (node (lf 16040419495) (lf 900803498022076440) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297862) (lf 7379535399074901999670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389533805) (lf 1098971775351734284) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268876947) (lf 3506545) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399027) (lf 1008916277358231624) (lf 34638710399027) (lf 34638710399027)) (node (lf 729111) (lf 8855355999663247949896) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 828753601639153702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12684894363) (lf 10940039198) (lf 12684894363) (lf 12684894363)) (node (lf 17114325151) (lf 9372026936926361485336) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 1004406082002976804) (lf 2056347) (lf 2056347)) (node (lf 8523849851) (lf 6936804524210208047140) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282290311) (lf 900819991971561526) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 7822284270745919422504) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 1153011673687425032) (lf 7047258181) (lf 7047258181)) (node (lf 141304358904001) (lf 936853181466918960) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 141304224686273) (lf 1062957271447273520) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1080963977066709046) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 8855446054063609479208) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 1153012773199069192) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261177481) (lf 3506497) (lf 1153051262549065832) (lf 110512261177481)) (node (lf 16040386703) (lf 756691608480841758) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 107756703318028) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295408773) (lf 3187075) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550600218) (lf 1080976070419546188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974919) (lf 9298086864632337252424) (lf 974919) (lf 974919)) (node (lf 141303419314385) (lf 1062942981286101034) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14832607381) (lf 878304192522305566) (lf 14832607381) (lf 14832607381)) (node (lf 35738356228145) (lf 100066161770526) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389402717) (lf 122606686961702) (lf 8389402717) (lf 8389402717)) (node (lf 17114833147) (lf 7674692301558441803812) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1153051258925187122) (lf 1089541)) (node (lf 31339370061833) (lf 954870336271843392) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 113262180548666) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 8781496930589865377800) (lf 15638257831) (lf 15638257831))) (node (node (lf 1207006482449645572) (lf 3457357) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 102816619585683) (lf 918826692624613416) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178595529) (lf 7822284280641524072506) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856897103) (lf 1044938474622779404) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 6715326495144419672198) (lf 107213658325027) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150619963546) (lf 7379409281792660979736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1630359) (lf 8855446074954330406990) (lf 1630359) (lf 1630359)) (node (lf 1675403390463279188) (lf 882808891795603516) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 8191075032088930599054) (lf 878304193193394216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 869299194305118368) (lf 7084387480700872769566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1040479) (lf 122608163455024) (lf 1040479) (lf 1040479)) (node (lf 14020088509751603462204) (lf 1153022670817132582) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 8781532987974186729532) (lf 9597689991)) (node (lf 1400875) (lf 954875284275494988) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 116561655005256) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 1062930883167813644) (lf 15638257833) (lf 15638257833))) (node (node (lf 10671480967) (lf 3440987) (lf 10671480967) (lf 10671480967)) (node (lf 105015777091751) (lf 17046831230) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265082710607389065360) (lf 9298113878533520130106) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718443) (lf 1062937482520002574) (lf 17114718443) (lf 17114718443))) (node (node (lf 101715631349909) (lf 102265521307706) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956091) (lf 139648178307096) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272217) (lf 116009482878988) (lf 15101272217) (lf 15101272217)) (node (lf 2023667) (lf 1071984265401319528) (lf 2023667) (lf 2023667))) (node (node (lf 12953329809) (lf 13087801408) (lf 12953329809) (lf 12953329809)) (node (lf 46734412128261) (lf 8855337962174994251806) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397716005191888) (lf 140752455172156) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9335178535360133824700) (lf 8707691958588081111082) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9740205152083657170950) (lf 3277107) (lf 8781587032269226901566) (lf 9740205152083657170950)) (node (lf 3288637453) (lf 1135039060579942512) (lf 3288637453) (lf 3288637453)) (node (lf 1695823) (lf 123159530176596) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1062939679260966924) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719513) (lf 1135009370343440442) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726248130400632852) (lf 8855365002464456196160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 765702107344224292) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3959644171) (lf 878304192119652376) (lf 3959644171) (lf 3959644171)) (node (lf 17114341567) (lf 8265060162915189489688) (lf 17114341567) (lf 17114341567)) (node (lf 1810635) (lf 116011228725310) (lf 1810635) (lf 1810635)) (node (lf 17248887001) (lf 1153014974101405732) (lf 17248887001) (lf 17248887001))) (node (node (lf 1026913085091496068) (lf 16107462768) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302198343) (lf 113260972589096) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 738678308946083848) (lf 1892515) (lf 1892515)) (node (lf 9445881521099733975230) (lf 1044936275599491120) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 1062963868517138480) (lf 1335429)) (node (lf 31339370061863) (lf 878307492936286266) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 105565330604086) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 846751500763267080) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130853293572238) (lf 864777999537930270) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412361) (lf 8265042165009354391606) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 130849266073612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691192343) (lf 3416479) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 1080977169931173966) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777875) (lf 9372026963314640552008) (lf 1777875) (lf 1777875)) (node (lf 1153054011731837136) (lf 104464342564912) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 120958896832666) (lf 900827138461597726) (lf 120958896832666) (lf 120958896832666)) (node (lf 1441187619047702584) (lf 112160789856286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305045) (lf 122606955397162) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 8560145024297365651492) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 7674728341350577111096) (lf 4630618117)) (node (lf 101716168335525) (lf 1144021520621748288) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893214411) (lf 138550948364346) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 1153025967338799112) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1216014781350232070) (lf 3457359) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1089973376418857106) (lf 1134999474738790440) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595473) (lf 9371810782835944980538) (lf 132505178595473) (lf 132505178595473)) (node (lf 13503584177088541573222) (lf 140750105313292) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10330428896601853558792) (lf 107212585435160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575931) (lf 7084306412609045069848) (lf 4362575931) (lf 4362575931)) (node (lf 6510288981) (lf 9371954912317672259668) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 1071960076145508412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140077751713934) (lf 954870334661230632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620096901280) (lf 8855274911780210950174) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 2089183) (lf 129756532932656) (lf 2089183) (lf 2089183)) (node (lf 139105067245757) (lf 1153051258119880742) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 1153035866433257532) (lf 10134610055)) (node (lf 1053944578863022218) (lf 1144026468625399884) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947084) (lf 139651399532616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 103364830920716) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600770206283894702214) (lf 3408225) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653869361651925142) (lf 927841588460765238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609772716176) (lf 9371954898024021098554) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040911055) (lf 1153024868229808142) (lf 16040911055) (lf 16040911055))) (node (node (lf 119309428072601) (lf 109964250185800) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576148511) (lf 7379535382582227583000) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 14160363532) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 140753461575790) (lf 17114783987) (lf 17114783987))) (node (node (lf 123705863905425) (lf 13690830883) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840344261) (lf 9298086841542593069086) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397715736690848) (lf 140753326932051) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 14093884496544902529118) (lf 8560136020396645777450) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 110510650499207) (lf 3178809) (lf 1153052359242137662) (lf 110510650499207)) (node (lf 7315267597) (lf 1144052856904466556) (lf 7315267597) (lf 7315267597)) (node (lf 61028197556239) (lf 131956428636256) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250155) (lf 828755793682972684) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 954868683783176256) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 9298167925027583557696) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510795824) (lf 855774099891798052) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1532059) (lf 954870333587488792) (lf 1532059) (lf 1532059)) (node (lf 140200551866551) (lf 8855364980474223640600) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056415) (lf 17181696160) (lf 2056415) (lf 2056415)) (node (lf 1153056760913527000) (lf 855774093315014692) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10847144904496058220550) (lf 16913031292) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 138549740404776) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851)) (node (lf 17249067261) (lf 882808885621522480) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1071984262045827120) (lf 1335431)) (node (lf 57728185999399) (lf 954870335869190202) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 116560447045686) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 1062924286098276360) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3408201) (lf 1138699) (lf 1138699)) (node (lf 7583703081) (lf 1008893187614048286) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 9298086854736732602422) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135039063399416036) (lf 846777889042399244) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 1080987065535823968) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 9298086866831360507980) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 129753110380592) (lf 7852679219) (lf 7852679219))) (node (node (lf 34636696870927) (lf 1080971123556745246) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115691421881) (lf 131951999451166) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832804045) (lf 1004406082405629994) (lf 14832804045) (lf 14832804045)) (node (lf 16846250171) (lf 8560172045895129923620) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 1153051259327840312) (lf 13221568645)) (node (lf 101716168319113) (lf 954873085252239432) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893197963) (lf 113262583201856) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040680) (lf 9002947931467330224136) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 87420906365063) (lf 3473749) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638441930791) (lf 12886081600) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353741) (lf 9298059835337991585850) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194347) (lf 1062957271447273484) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573028832560971784) (lf 107212988088350) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559227) (lf 105563317338136) (lf 12953559227) (lf 12953559227)) (node (lf 6510288921) (lf 9298240000213807661152) (lf 6510288921) (lf 6510288921)) (node (lf 139104664461525) (lf 1071961175657136190) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15100813471) (lf 12215148598) (lf 15100813471) (lf 15100813471)) (node (lf 1614019) (lf 7600923336363444011038) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1004406083345154104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224653533) (lf 855777391849898026) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 8781713131959281877052) (lf 7305658333200028598407)) (node (lf 7315267627) (lf 1080980471888609364) (lf 7315267627) (lf 7315267627)) (node (lf 130306960662733) (lf 131955086458956) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145129) (lf 765702099425329164) (lf 16175145129) (lf 16175145129))) (node (node (lf 114909770817673) (lf 3514795) (lf 114909770817673) (lf 114909770817673)) (node (lf 1515577) (lf 1135007171320184886) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 7600959383852160712768) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 846758097833033748) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822186296669536392) (lf 138551552508028) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11732696719070832541726) (lf 8855274908481676066840) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1007699) (lf 129756532932620) (lf 1007699) (lf 1007699)) (node (lf 16577781943) (lf 8560036937906308562980) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 13826023502) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 9298239963929923944478) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 765686706262343688) (lf 1892581) (lf 1892581)) (node (lf 115457101795695841518534718) (lf 8707718980185845383210) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 84122371432581) (lf 3391803) (lf 1153052359644790852) (lf 84122371432581)) (node (lf 7315365901) (lf 819738704729260056) (lf 7315365901) (lf 7315365901)) (node (lf 100949364644900102929465358) (lf 139654083887216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 936842186350477324) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1243006692703223812) (lf 3375473) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416524441) (lf 1144019868133081152) (lf 12416524441) (lf 12416524441)) (node (lf 729171) (lf 9372081002112122585152) (lf 729171) (lf 729171)) (node (lf 141303419363565) (lf 1062939682751217700) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550627475) (lf 1144021517937393688) (lf 12550627475) (lf 12550627475)) (node (lf 12819292319) (lf 9298167903037351002136) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 122606552743972) (lf 1728667) (lf 1728667)) (node (lf 1153056760108089528) (lf 1062939679261065252) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 11342766215) (lf 17047249022) (lf 11342766215) (lf 11342766215)) (node (lf 13893165191) (lf 7379535391378320605224) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 7231862342004387381256) (lf 1876069) (lf 1876069)) (node (lf 17249067233) (lf 1071960072789655600) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 140753326932016) (lf 1597579)) (node (lf 57727649128485) (lf 1135014320964337722) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 139650191573046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 7231970428395444469768) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3539273) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 11275468840) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 9371954895824997842998) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135039063399366860) (lf 1071957873766367244) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12282159251) (lf 3506559) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 1144046256412147824) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827015) (lf 9372026965513663807564) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 846777895753318456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777367054) (lf 11274616867) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115557171361) (lf 7084369466302363254814) (lf 106115557171361) (lf 106115557171361)) (node (lf 1810637) (lf 1098994318964588586) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347548) (lf 846767993437683750) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 882795696851320965) (lf 3227925) (lf 1153025970828460092) (lf 882795696851320965)) (node (lf 1044936279962468516) (lf 1080973874818842696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388921925) (lf 138551351017536) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960214593576) (lf 1062927584632881164) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113810124972175) (lf 3424599) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407855638) (lf 14228258900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085524113) (lf 9298077849736501100602) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735759) (lf 140753058463756) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954929289) (lf 1179715) (lf 88520954929289) (lf 88520954929289)) (node (lf 138551351550138) (lf 116558433779736) (lf 138551351550138) (lf 138551351550138)) (node (lf 1777877) (lf 1004392885984198664) (lf 1777877) (lf 1777877)) (node (lf 7986896951) (lf 1062963872007028816) (lf 7986896951) (lf 7986896951))) (node (node (lf 123705863954577) (lf 13087752250) (lf 123705863954577) (lf 123705863954577)) (node (lf 46734412161093) (lf 9298023791147809767454) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 1062965523153518652) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445872513900345131228) (lf 1062942977795948586) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 7674728344649111994430) (lf 40134926082057)) (node (lf 4093992973) (lf 1135030262339436640) (lf 4093992973) (lf 4093992973)) (node (lf 1062963875027697860) (lf 123159127523406) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449976939) (lf 855774093314916364) (lf 7449976939) (lf 7449976939))) (node (node (lf 936836693155233928) (lf 3228003) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953443865) (lf 918836588229263418) (lf 35737953443865) (lf 35737953443865)) (node (lf 1744981) (lf 8855355995265201438784) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 1153025968144105492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080595987) (lf 10200834072) (lf 2080595987) (lf 2080595987)) (node (lf 12953575607) (lf 9371810764144247308312) (lf 12953575607) (lf 12953575607)) (node (lf 1007643) (lf 14161281072) (lf 1007643) (lf 1007643)) (node (lf 17248985321) (lf 6789167521225479897124) (lf 17248985321) (lf 17248985321))) (node (node (lf 1351717) (lf 15033720928) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 102265856147496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 1062924286097981448) (lf 1876131) (lf 1876131)) (node (lf 141304358887615) (lf 1062947375842476080) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 110511187370117) (lf 3375425) (lf 9003074071839315427408) (lf 110511187370117)) (node (lf 12819193999) (lf 918817896531591192) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 7822257256844736544822) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194637) (lf 140748897206284) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295408787) (lf 3178869) (lf 14295408787) (lf 14295408787)) (node (lf 34638710399019) (lf 1080973871396290632) (lf 34638710399019) (lf 34638710399019)) (node (lf 680007) (lf 9298077857433082495048) (lf 680007) (lf 680007)) (node (lf 141303419363537) (lf 1062940782262845478) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12684845205) (lf 10603749406) (lf 12684845205) (lf 12684845205)) (node (lf 9371810785588751548574) (lf 9372080980121890029592) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9224371956932425629850) (lf 1044957720103157796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615731) (lf 8560118002699601379364) (lf 8389615731) (lf 8389615731))) (node (node (lf 15503646887) (lf 900827140072210486) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 8265006128515753967656) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 747672308155727880) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 1062953972912341040) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 1106053) (lf 141304224555201) (lf 1098986069003108400) (lf 1106053)) (node (lf 31338833174565) (lf 1080971125167358006) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 9371954888128416448552) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 765686706665242632) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261243017) (lf 3522881) (lf 1153052362329145452) (lf 110512261243017)) (node (lf 16040583311) (lf 10604380190) (lf 16040583311) (lf 16040583311)) (node (lf 44535523156041) (lf 9371810780636921724982) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873101) (lf 114354578391052) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954846693886673028) (lf 3219847) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559987) (lf 1144026465202847820) (lf 105016045559987) (lf 105016045559987)) (node (lf 581655) (lf 9298113886230101524552) (lf 581655) (lf 581655)) (node (lf 9445818464107210014928) (lf 140748898172970) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 103364831690900) (lf 864780749256523806) (lf 103364831690900) (lf 103364831690900)) (node (lf 35738222010417) (lf 102265185058846) (lf 35738222010417) (lf 35738222010417)) (node (lf 6241820749) (lf 1004403883113906214) (lf 6241820749) (lf 6241820749)) (node (lf 16980599027) (lf 8560136017098110894116) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 872488965) (lf 3211529) (lf 7674692312553558081592) (lf 872488965)) (node (lf 57728186064937) (lf 1008913531800387648) (lf 57728186064937) (lf 57728186064937)) (node (lf 7181295691) (lf 116560715481146) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 1153024867827154952) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3359055) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 927833891879370792) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858284177) (lf 8265006138411358617658) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826572574799) (lf 1062952873400696844) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253401) (lf 107214597963811) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 8264852997332330070040) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023575) (lf 9298167932724164952142) (lf 2023575) (lf 2023575)) (node (lf 1675407238955302996) (lf 936852087324147772) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 8191210140627843104918) (lf 878307491728326696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231151800) (lf 7379535385880762466334) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778271) (lf 116011227922480) (lf 778271) (lf 778271)) (node (lf 141304224768237) (lf 8707709970787567370278) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 1153029269363392572) (lf 10134560903)) (node (lf 12550758539) (lf 1008918479804039244) (lf 12550758539) (lf 12550758539)) (node (lf 59928551661581) (lf 123158724870216) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 90170691190796) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955783) (lf 3490139) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107859607) (lf 837769595913191478) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855378520966094717072) (lf 9371900854828492554298) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040943823) (lf 846754799298150414) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715094446217) (lf 107214867136570) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356211743) (lf 8264961083723387158552) (lf 35738356211743) (lf 35738356211743)) (node (lf 1777865) (lf 122606552645644) (lf 1777865) (lf 1777865)) (node (lf 2089207) (lf 140753058922600) (lf 2089207) (lf 2089207))) (node (node (lf 15100813457) (lf 13422362659) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 9298059819944828796958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 140751649882174) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9445872510601273245884) (lf 7010609518202224869418) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9740205152083657170948) (lf 3309875) (lf 1153035866567475262) (lf 9740205152083657170948)) (node (lf 7315267621) (lf 1144046257687216240) (lf 7315267621) (lf 7315267621)) (node (lf 44535523106831) (lf 131955623329876) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846282987) (lf 140748494503948) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 3228009) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 1144016569598197818) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771141) (lf 9298086860234290741312) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129454063665) (lf 90170691289124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302683) (lf 878307490654584856) (lf 1302683) (lf 1302683)) (node (lf 140200686117023) (lf 8855355973274968883224) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056413) (lf 122608298491966) (lf 2056413) (lf 2056413)) (node (lf 17248886969) (lf 801730896981262372) (lf 17248886969) (lf 17248886969))) (node (node (lf 125355399856260) (lf 16107044931) (lf 125355399856260) (lf 125355399856260)) (node (lf 6912811079) (lf 116559507521576) (lf 6912811079) (lf 6912811079)) (node (lf 1990891) (lf 87970057420808) (lf 1990891) (lf 1990891)) (node (lf 9445881521099197104318) (lf 1062950674377408560) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1597573) (lf 141303419248833) (lf 1071971067906097200) (lf 1597573)) (node (lf 26940786663433) (lf 900827140340645946) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 109963377180726) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 882780298319101960) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130854635782286) (lf 900806796556959774) (lf 130854635782286) (lf 130854635782286)) (node (lf 62127843434569) (lf 9298059833138968330294) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 134148203610124) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080563219) (lf 3441021) (lf 2080563219) (lf 2080563219)) (node (lf 138001394393267) (lf 1135020365459718222) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827033) (lf 9372081006510169096264) (lf 1827033) (lf 1827033)) (node (lf 1153054011731804368) (lf 107762877497392) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 120958896783508) (lf 918841536971112478) (lf 120958896783508) (lf 120958896783508)) (node (lf 1441187619047702576) (lf 113260301500446) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 950357389318963242) (lf 15101305037) (lf 15101305037)) (node (lf 17114816747) (lf 8707718976887310499876) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 8707746009480191049784) (lf 4630683653)) (node (lf 92919941079177) (lf 918844286085726280) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 139650460008506) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 7674728314962298044424) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 3375445) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 1144006673993547816) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 7822320309438543102010) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666995278) (lf 936853181466918924) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10330573011789929414664) (lf 86871082557470) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311931) (lf 8264898033328603856920) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973385289) (lf 9298239993616737894484) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 140750106132540) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805829785) (lf 1135014319756378152) (lf 10805829785) (lf 10805829785)) (node (lf 1597507) (lf 9297996769550045495326) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 129757338239024) (lf 1826975) (lf 1826975)) (node (lf 139105067180221) (lf 801734195516145706) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 8707908141265799938108) (lf 13355835527)) (node (lf 3288686629) (lf 1008919579315667022) (lf 3288686629) (lf 3288686629)) (node (lf 130306155323595) (lf 113263388508236) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241449) (lf 114359947362316) (lf 15638241449) (lf 15638241449))) (node (node (lf 88520417992841) (lf 3440993) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076626847213796245654) (lf 954863186225037366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 9298239979323086733370) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 1062937482922655764) (lf 17114718415) (lf 17114718415))) (node (node (lf 6789122479188201341064) (lf 112163273441356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705591) (lf 7527109335172172431384) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 14965669900) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 747687701318516772) (lf 16577880247) (lf 16577880247))) (node (node (lf 8265006124671624741008) (lf 13691543628) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 112713432342661) (lf 8855446048566051340318) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 140753327775852) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 8707709972986590625834) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 92919001325703) (lf 3211577) (lf 1153055657777070142) (lf 92919001325703)) (node (lf 4093943821) (lf 711652313672171544) (lf 4093943821) (lf 4093943821)) (node (lf 61028197523471) (lf 138553498501216) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 846770192460890124) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (node (lf 106115288604825) (lf 1008911879311720512) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002018649834406036) (lf 9371954901322555981888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488242360368) (lf 882795697656070180) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671579283) (lf 1008913529116033048) (lf 10671579283) (lf 10671579283)) (node (lf 12819325087) (lf 9298086838244058185752) (lf 12819325087) (lf 12819325087)) (node (lf 1826971) (lf 1004393987374891044) (lf 1826971) (lf 1826971)) (node (lf 1153056760913526968) (lf 882795691481890852) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 88859811120682653817520134) (lf 17046683683) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 139649252048936) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 738665108900970504) (lf 1990819) (lf 1990819)) (node (lf 141304359002353) (lf 936852081955274800) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 140753058463792) (lf 1597575)) (node (lf 57727112241161) (lf 1008908582051905594) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 123157516910646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 140746615554056) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3424585) (lf 1006739467) (lf 1006739467)) (node (lf 7583834161) (lf 1080950781652107294) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 8265096208204882935862) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 882806686598234124) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268893319) (lf 3408255) (lf 10268893319) (lf 10268893319)) (node (lf 105015911211163) (lf 1135030261064368224) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728711) (lf 8855446073854818779212) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 130852622024752) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960965571011592206) (lf 1134996726899245086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691421857) (lf 138549069316126) (lf 106115691421857) (lf 106115691421857)) (node (lf 16980353237) (lf 950367284923760682) (lf 16980353237) (lf 16980353237)) (node (lf 9372081034555501134010) (lf 8560226089090658467876) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 7231979464182001549372) (lf 11074183301)) (node (lf 128105521160357) (lf 1008916280780783688) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772246155) (lf 116561118134336) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 1153035862943596552) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956871) (lf 3490133) (lf 9731956871) (lf 9731956871)) (node (lf 34638307680295) (lf 13422952520) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 9371846811632964010042) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735783) (lf 140750642249740) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520954929301) (lf 107213659177000) (lf 88520954929301) (lf 88520954929301)) (node (lf 139101174472891) (lf 109961363914776) (lf 139101174472891) (lf 139101174472891)) (node (lf 5973286937) (lf 9372026976508780085344) (lf 5973286937) (lf 5973286937)) (node (lf 1135041812513980628) (lf 140750240350270) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88521357598865) (lf 12214362166) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630403) (lf 7822284265248361283614) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1004407182856798264) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224653501) (lf 882798990016774186) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1122313) (lf 3260711) (lf 9003074060844199149628) (lf 1122313)) (node (lf 4093992997) (lf 1135023667417153620) (lf 4093992997) (lf 4093992997)) (node (lf 130306960629957) (lf 138552156323916) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789159081) (lf 90163174998028) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 87970662170760) (lf 3539297) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558569) (lf 1144014370574942262) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728707) (lf 7822320312737077985344) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 1062930883168043028) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7969822190145161576584) (lf 139651064135806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691405495) (lf 9371783742546483036184) (lf 106115691405495) (lf 106115691405495)) (node (lf 679963) (lf 17181597708) (lf 679963) (lf 679963)) (node (lf 16577896633) (lf 1153012775078117412) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368227) (lf 14228414548) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 9372026940224896368670) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 74770012012552) (lf 1925349) (lf 1925349)) (node (lf 141304358985975) (lf 1153025969620500522) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 92918464454789) (lf 3506491) (lf 8707908152260916215888) (lf 92918464454789)) (node (lf 12819194023) (lf 837753103238774808) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929432590) (lf 139654889193596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478797) (lf 1044928579017981964) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1243039678052057092) (lf 3457393) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 864792845495894168) (lf 918844284810657864) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 729159) (lf 7600977402648716738632) (lf 729159) (lf 729159)) (node (lf 132507192107217) (lf 140748495519780) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12550627467) (lf 878294296917508126) (lf 12550627467) (lf 12550627467)) (node (lf 17114325175) (lf 9371954879332323426328) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 1004403882979688484) (lf 2056395) (lf 2056395)) (node (lf 1153055660596461752) (lf 140748494602276) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 15503532199) (lf 878304194132918326) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 8264979106917989695528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 7674584199774221926408) (lf 7315726437) (lf 7315726437)) (node (lf 17249067201) (lf 1098981670956531760) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335443) (lf 3293443) (lf 140753461166128) (lf 1335443)) (node (lf 31338833158153) (lf 1144021520219095098) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 105565599039546) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 7674692286165279014920) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3244363) (lf 11476885643) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 819747500822282280) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178595533) (lf 9372080996614564446262) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 855787287454646284) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3539327) (lf 10671546503) (lf 10671546503)) (node (lf 7010609527555859234970) (lf 1144052853481914492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023647) (lf 9372081008709192351820) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 855785095008075832) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 11275624488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197728441) (lf 8264961087021922041886) (lf 141300197728441) (lf 141300197728441)) (node (lf 2072797) (lf 140752455024682) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347516) (lf 1044926379994775590) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 7674728343549600366652) (lf 1006706695)) (node (lf 1044928033423917192) (lf 1135017070347386952) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 139650862661696) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 765693303332175884) (lf 16175145191) (lf 16175145191))) (node (node (lf 13892722831) (lf 3490135) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 15033565280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178546321) (lf 9371864826031473524794) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114734831) (lf 1099008059235991564) (lf 17114734831) (lf 17114734831))) (node (node (lf 101715631349911) (lf 1597584) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 123155503644696) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 950352988990685192) (lf 14564368537) (lf 14564368537)) (node (lf 8523800679) (lf 1071971071261786192) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780625) (lf 12885426211) (lf 10805780625) (lf 10805780625)) (node (lf 55530505183301) (lf 9371810767442782191646) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 1062972120223285308) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445872513900345131196) (lf 1098971775351783466) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9740061028098481635332) (lf 3244337) (lf 1153029269497610302) (lf 9740061028098481635332)) (node (lf 7315365931) (lf 1135030264486920288) (lf 7315365931) (lf 7315365931)) (node (lf 1062970472298815690) (lf 131955220676686) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040960235) (lf 882795691481792524) (lf 16040960235) (lf 16040960235))) (node (node (lf 114359947894920) (lf 3309923) (lf 114359947894920) (lf 114359947894920)) (node (lf 1405158271937331240) (lf 927843787484020794) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 64327135043605) (lf 9298077853035035983936) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 8707800032884510294036) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080595979) (lf 10939990040) (lf 2080595979) (lf 2080595979)) (node (lf 106115691372703) (lf 7527172385566955733016) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608356753915930) (lf 14966587440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248985273) (lf 6936741473815424745508) (lf 17248985273) (lf 17248985273))) (node (node (lf 92370051022980) (lf 15033172035) (lf 92370051022980) (lf 92370051022980)) (node (lf 8412670170696942895236) (lf 105564391079976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 140746615259144) (lf 1925351) (lf 1925351)) (node (lf 140204578824383) (lf 846777889042399280) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110512261111941) (lf 3408193) (lf 1153051260938453072) (lf 110512261111941)) (node (lf 16040583339) (lf 927825095786348568) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297806) (lf 8264979114614571089974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792429645) (lf 101158828245004) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268876933) (lf 3277173) (lf 10268876933) (lf 10268876933)) (node (lf 33539064487979) (lf 1135017066924834888) (lf 33539064487979) (lf 33539064487979)) (node (lf 974931) (lf 9371864833728054919240) (lf 974931) (lf 974931)) (node (lf 141303419347177) (lf 93469226172458) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12684894357) (lf 13087522846) (lf 12684894357) (lf 12684894357)) (node (lf 1581121) (lf 92369580261406) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 140751649669156) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 8707691955289546227748) (lf 8389615723) (lf 8389615723))) (node (node (lf 127005875298439) (lf 918841538581725238) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 7527172394363048755240) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 6936723444023752441864) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 140750239547440) (lf 17249050849) (lf 17249050849)))))))
set_option maxRecDepth 524288 in
private def p35438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c7c1c38f0ca333108c230519780ae04ca8cac1212309464e0778130a3231354275518f91aa234a8c6c59f0f79462e0e385c89c6b197c3798e34a313039c15450a3a14604c28c3c10b226946160d89092812716b41bd86bf0fd1024604880070125460e3c88785067946062c887c0a243192489048618c3e1814430517f89f616e28bec72b0e6645ee36286cb0be545e635f87e2a2eb1fcc3a385ad0e521cbc3c29174a2ef1e0419787a0a2eb1f8c8b9c6b10d6e17ca8b8c54b02a545b62d2916ca2df245446551278b4a449a1afc5af06be04840d3516d8b72232c48a9127908e244c893516b80d245a603a90b8a23f152c88f512d8b4a44b2866c11f219905c60b880af0349459e84a838d22cb234c8b1c8d51109445e2d481c3222d45862a386530ee944ce2d485432265457e3bd909522a24576465915b922a244a8acc59b0d1e1f0a8abc5a50e820d243e75155919642528a9c101031545462d2874106a61f3a8a7c2490be545361b58121213944ce0e49132a29714d42dc51498f9e451e4899145922a21f41c651438696169c896c585221a44b448584f9121a23342dc51418e820d24896513f81fe03ec011513d8b52445a89dc3ed083d44e685a87a0a26f243448551358b4e0d0c0b08198a267164c40685c89163102444ac8b1121a2252898d0b5212922ce48188b2a25f133c29684e50c7a4252896c5a50ef644343e7912b9216243448b5129916224344205127833214243e7512586e21f921adc7910e8e16b43fb835b0fc9445e2a19116a24704540a950b5a16a242a890c7470b5a18fc2f9878f0d621f8a88fc11902a5447626a8733217e17ca88dc7290e5e17ca88cc8d5109d445e2c887ff0b9144561c69113908e444648a887ca21f04643a982cca21b1dec3d050fd886e15f234ec5a90d3943ee29e8770a1eb14ec2cc84eca1b716541e584ec90a70184315c853120a2092314c62b0c5214a2861c79121171d4c3f2405383ae18ac02948e7800637dc4738e109c6b181434b4e33813e15f2718c1db21b5013602685288b7f144428985be9c5f1d2c70cc5470cb21dca705c5990319224e46488929c030fbc20f4de387e2008a6f0c3b109be0f226edc34306822e12473c2651bb521b629d852890cb181c32d48618de6196a029c05304011dde01c90c28edf1dbc28987769073217c417c90111cd205632f869482eb05dc0ba802290270d6418f47138dea1a5215bc2b710a50b7e483882e856f204c43682de853f205400241f18c221a52001ce1121f638440018e1f04d2376a0f3c6dd0c69000e0ea8003004a079a001ce111c62000c6ed40f7a1ea0a6a001c83d1bc638440ea82531c16199441c8e350f72079c87e869b10ca093421d8e1905f20c240718e29000620f407b8de28007074c00180971bc20a0413c8e331c02187415b829f03e103de07181d3014a03dc41684dd10261cdc4308713054520f60ea908a907338441298e0b03aa199441c81e681ef03dc052883d120220c222bc45708a215f241cce1104a6382c0ea8009007621941268e2f1c320be426f81d30e2a038c41c4e319c6209b46ed483981ee0a8c41c910b920a2182422c1331047208c42247c78aee117a0f2c1d50c1607923dfc7bf0ace1f1a884c611220f07540f243e1876a0f82882c0530a51440e30f865aa203224447fc8f311fd43fe30a81e183aa078246ec1d511b9436e07390da91c3241442948218ba6208447050fd9c22075400481e721f7376c308826d1c6143e634990f78cc2198c2be50f590a6241442e41ff8be6008c0ff85f300461d54875c12305a121966ed80091c220754134826d1c3e38c418690ea903b2074432486382da0c8a14fc863053d43ce0ea81e6a1e32184482886ca1df0ed401d861707b943b61da803b0c2e0f7a875c665049907ae0e881eaa1d3075430581e0a1cf199434b486390aa241c43144638a2a0b4222ec4630aca1172872c43108bd438e85c818ea1c314ec86fc59909dd4376418888f9202223a86dc7190559077e0ea81de83c7075401d861703c5436633780a10499237630a8719055a002c0f34819903223742e9469d8b1a14e42e346998d32175c34e50d7922a211a86ac1db02d205b415650d38082186c0f6450f8a1e1434868c16b0b8302842be45bf8b5217042df87e30aee11ea44cc8f91131433e2d48541097a171a866c0b52161432e10882051bf143262d4854310121722863c5a9093a10b423e50b182ce0692209c5ab2161102e209840b0a5143163ca87930be510860b8802288371084288841aa1870ed4274861307c143060ea861703cd42fe33486670af942f6219857d0cce120a85dc54902a942e60b4816b004542de2a481568c7b233431dc90d1161173e31e85cf0c7542d648688cc8a07142428187cea16716ac1f6842d093611f2858c3ed090142be3c887e6a15b16a4257858f0b8942ae3c587c4a15310b422c50a78b5a1d4c3c887eb05020c92852c7910e360ab2851c847122a20fa850c2ed0a96055a190c7cf02b3213c46a891c829f056428a814e86230c4404f824c863f0c842bd831e82df046c0b781aca13f1a2434885f2a13b05cc0d3509b8a46144c043841ca13306bc8495097868e424284ac5a10a5a16042dc509382ce069a848c1110331423e29a85b4a11b17ac2eb908b806e079a844c0e70555) (ReplayFast.packedGroup 6 0x58490541ef83a207ba2dac5a10b694a6e08881998b4e066294cc5350b6f16842db529780320ab28d2c53b0b2a469291dc167035e04540d347d38b4a1f4a84bc5a7212d472e2d491caa313152c91d511f85da447a87ac1db2311433626a90f49c5f0bac71750b18b5e4332857c5af216142962d690ae9bef076c85243d9876a0f621efc3b507bd1c7626c871c8623076418840ed89b603b2100c1d70401172e2d485ca8b9316a42e445c78b52171a2e2c5a90b8913ce26a84f289db135427644f189aa13c221cc3b908710f6e1da83da87bb0ed41ee447d8b5611f22e6c5a90b990fde1db83f6849b0764126447f8b5611fa23dc5ab08f512062d58480890716ac24147eb8b5a1faa3f1c5ad0fc51f9e2d687e68007000c6fb42ad83b60ab2155c1db05550aa60ed82a8a113076c84450a1823242820d5c5af0355424e2d79092834b16bc0d241a78b5e069a0d4c5af03511f962d687e48fd316b43f444af8a8212ba903c36b240d0d7e0d9835ea4231e1490851af8e9a46ba86cc1d921b142b62a090ac82df16bc0b75295804644fc0898150a5270f3c22d51e58b2616a40e391e4a52300d422d528f8c5e1dba8e9c7710ede48543a291d2a51b151c3298772a51703bc0c4528982420dd40d6c5af03594a1e29e87310ee146162d7812106ea4612942c5af23094a0e1de8404a50316740c4527f832e156c239527d884a112293dc013020d49e6086908f8a6a168409991c9211d49de29a92732129485e92a921707b949d6216845ea4e7211446b51b3821646ca938c5470ffa49be329876ca32b02ec0b9836f0b5e06c40d447358b5a0de48ca472d8e6a1cb48b9526d8b3204140c4526b8d0a47ba934c5ab07da14a2933c7c90ef620443d086530e3e1dca204c153029e149c02b87730c5e102205ac5ad0e8e02d2932c875109105c62d78170a4c7048416644af8b52163c25785c6916f22dc48844b58b5212d2930c7470fe644962d680b58f224492057c0af016a008a2dcc5a10b71497e2d3810b033149762469238a4b7471c0995259a2220e4292bc87d071d49563c487870be5494e2b4857b0f89225e4818896a4a34724096524f85ee40aa926c5f322361d143b652478d16491a925c5370265210e421890311020e32924c4f9229148a62c89228a48f1a142f952458fde1e148bc521f8f0a0dec90f4913922a169448987cea2f316b48bc52438ffa1e142d6874722f149060298528a47f1e0c2d2834f0e821f3a8b6d16d247b13ec27c8320a4771d2c1768774a3331ba423886732331422e2d783792115138e26784e289d713ac8d283d10d2d48e61f28406a46f03bc277c53d09dd48d616b8299072148ce3f692318e8e1dc2917c3bd0805430e2d687ed2185207e00288c9103d452e2d3914aa45b042c09850918b4e0d4c848522b8b5a430a45bc8d5116d229e48a88a6826b187c368412d826a13ec096522990062222913c7470fda45d4912c76d235e448290fc5ad243d13be26a84eea34b13548d250db89aa436a911c8d7110e0e4a910c3cd08b9487e3f786bf0fcd23de47c88f6a43b145490dc5270ee148662cd92178d1e1ef290ac7490c7e1db2909c6490d161c22908c5ad0fda1d1c3f244ef8e6213ba434c869122a483e43e8390a2b31ff48ac51158b4e4452889c34302160e348899134a41b44dc43f520b86a20c862d28320a29316948a4520984f60b22903c5af024205cc0d651e7885a15f2796c5a10b0a1dec8f342cb8d4e3cb2164c2c90a4e0b2a190c3210331481608081190a7e054a901c5670ad20c8a8a6c5af22994806197838ca1870db486151ffa2260e428fed111071d47ee04190b6a3f342e40c451f780ea01a401150e189aa438243ac90d10e947d626783bd09c147ce48a8868a2a716648a951f18d8a47ba8b5d16b029d22ee48a88bb0a1547be3a687510be5211e1a388472341458e8b28390a1bf135486f51458aba4542444c5a9097615042e24847908e0cbc8a248879112221a469c8d3065e458a8f6c91b115b23e445651eb8b3a1a3c8f4c4b908bd46fe2d38353237d479e3e7915d0b71479626085caa3bb16a40da91dca29f43148a7435f82ce0d7a2dac533093216d28f1c4d90af9453e1b48323064a0a9c8a751e18c4a196a8efc03100d242e40c651dd82420dd484951db8182008a8ecc4ad0901475e3a58770a3ab1dec8a844b58b1e12d42e251d38c9247442f951bb866e46ea8e8c6850f121ef28dfc77b237e4242277c59709dd473e05f90b2a2ff21f4442891511aa211c469917f0331452e8a5810b11ae0664428c88910a147361b482cca397163c25b85c6a393233c8e3c903108547163a487450be5470e2c991a8a3830e343c1816110fa449e48a9126a37f05648a851bd8b3e1e2c19c87c0a22b44540cc5163a2c60e32485c90d12161e8a8ddc78b0f8146e643e8885122a235442388d3033215442dc51b78692451e8a39156a2234444489509d8b5e427284cc5af022a0dbc84c509d86de42728dac5ad06ce069c2bd87e4a2df45bc42351b38a6a16840b090a3033146c63c7878d0be546be26c878d0e39213e4279163071d46b62d6879106e61faa8d5c4d50b2a13ba8d4c4d509dd469e2ce818ea34b0f2c27551a38b3a1284216845aa343044489a519f8b0a168443e88cb12120e3c2dd86e50f4546763028694a337)) (q (ReplayFast.packedGroup 6 0x229240cc09d004510ae40c842aa5db0d5c1d34639a5da18e29fbc66503e14fd635f87e6a7e742549f8d30511954fbe24f847ea7db42240c753eb806a0f829f4c3b90af94f9e35f87e8a14b1afc85253e58776116a9f1c33527b94f864059160a7bf03bc0c753dd86b20e9a9edc5810b6d4f6635e847aa7af45bc84a53d582da063a9e9c36524214f462b3857b031d4f3e1b286cf0fd14f3630f91b0a797149c0d653c983e643ac16482a500454f1e12381fb00454f163f287e9277a1dd43c7878d0c3e181c2f953c3a3621f8a9e0c91922894efe0b083510f0645b2328c1f3047901fe03f80228c8f191c32885f2a77b1fdc91853bb80124eda9dcc79106454ede2ce90e2a76b19643ba53b384920c929d8c59d0af94cee0b0933aa75f0d741d353ad84363fa29d5c6550edd4ea630783dca74f0fdc29452b982224ae29d2c78111794e8e08891d5269b1d042858918a18f4d340cb40c987ea032486353a18c260f629cfc7f524614e762188460a737463c2dc53998d1e1a2c1ee53978f221faa9cac0ef02a94e4e291841ea72304640ab538f87da11ea9c6d09f24aa1ef29c5c11702a14e268c785baa70f06fc041814ea4d71a2c9355385884a22f29c1c7450e394e0634784b90e214dfe2bc845ea6fb0f9494f537b8a96195417a8774a6f316042968493077a4b4a9bbc03907bd4dd632a82f50edd4b5e96b84e4a6e716748d1842d26e30f7c307845ea3a71ff48e9536f835a4db606080c5004542a624f90a8a6d70db43f5486f907621ba9b4c7f30e8e1dd29b3c2f526cb02040a75363822a05c4858913ea6c31fb43c2935f8e8e1f8a95ac59f25694d76153871ca6b714442928154a6b31d0496653578c9e17ca9aac61707c143962cf868f096243929a9c52702ad4d4645688d0a69f04540ab534d8a0e11ca9a5c489253d4d261a6816125354a5608b9294a68f456c453877b0d4e1f342828476a68b0cfc34f87eaa6871b2c362911aa683197c34b48c5809208f2356c8e3118a1ab299fc52309054c0e3c287ef26054cf6456891b0fa522c61de85871162138a99dc35124bd4ce631d928b09c54cde2d2810d0e82206c48e87cca66b1b0423d533388e247b43e640c7818e42ba998c59303194cbe25292f6a65b12ec2c985410b8d4cae0b3932982420dd40d35129a2521392993c121215d4c9644b8404a64715dc2305321806a022a1e8c53b0e660f448c8531f8ea60de43f5531d814e06b298dc6590c9e0f72989c16d06721e2c98952b982c24ae298cc37b262f1e443f253159232043428552d582da1e4496a53138f861f042be860d0cc61a5a988c62f08394c3e01a845ca61b0dd4955530b8ab21f32984c55d0f9d4c1e1238324a60b435c8ad9145a28a4242981c75306ee1f9288ec53922394c062f984330d6611ea97fc31d0af94bf6018808aa5f7225427052e586a64b948a852f98776117297bc3ed08f94bd690a92550f814bce218845aa5e30f9423952ef8c6a4bb646088e4a5d700d41ed52e98c1a1a52973c42f0af917362a188090b9942f609190bca5cb247488c819ca5c7150c40485c4a5c3150c3ff85c4a5bf02fc23f52dd8c7a138296dc7af0af947e62ce91f8a5b345742dc52d78c7623342dc48a5877a138c22488a511694b563f184790af94b4e271863b119a16da968c59323f14b3e08d8022a59b1dec3e752cb86f64842964c5350b794b1e2a38659253b4a7420e52c5877a3ce2961c61307b94b06216847aa57f029c1f28476a57b150c95dc5930b8d4ae63c1834d06414ade2128472a56b05b419c818aa56716dc31e84e4a563207c46152af8c120f72894d129025d4ab60f98290a55707cc16850eb83f243aa954c6790dd14a9e0f98240a54b19ac12650c180764302951d0d7119616f2950c6bd0f0a1f8a94fc42508e14a762918772a4ff464493cc03907b9499e05d9206a42710b423e51df83e60b228ecc44f0af946e63538470a3331d2c3b9518b805203c4030829f104d45fe1f6841685b70b6c93c512f806200d4276404b809614a2890c3d5232144762c685c4a1a700dc27850cb8e3e19cc3ce50bd823a008a853c48b0cf2112423888a7114124563cc9266921b168c8cc44098a961022483c72b223924162d1927e89d713542754903837e477a480c5a1237123e62d0917e91e71fcc89048ef8b0244ba475c5ab2179237e1b490a691b716ac8ec48d98ffa484a46ac5a92315232610790ca918f085c869419b8b4e066a0f4c1d103d116f62d085bc8543074c15042a383a60a8a0f6c1d103d90f1e1d883c687930ec41e444738b4611ca272c4cf09c9138626784e08b7716842dd47cf8b4a1f3a0cfc5a7033d065e2d38196833b169c0ce47d18b4a1f423e6c5a50f991f562d287d488ef168c23b44718b4611c223ac5a308e922fe46a88be9037235440d489b91aa226a40bc901102d20a648088289183241c460429f920e0a7a446c907111920ee483883a914b23e4452450b9206142a44fc90d113d228e48688a2917b245445e4873922a21ca43dc87b11d520de464883690572324415487991e621e22e9c9050ba5231648288ee9067241441945d391b2174a461c8df0ba5230646d85d28abf23142af48bf918e157a45ec8c10abd227e461855e8a1722f4285481b917e142a215c89f0855001640d8004902f205c002520b8f06) (q (ReplayFast.packedGroup 6 0x1240444db792020e426dac1d9049a17a40114d7b9b6a35ea6d4d223212935ee6dd8da9070e36da6bac27d064d351e6ba8d4f1aa6098c6a34d75a9ea35d41348d7aa9eb09941378da49b3f36cc6ac82531b3d53ce0b0925ea9e316b42d48dab8caa20426d0c60b047235de0199106846708cc6d5483b9076209a6a1c5df0d2d3506212877b296934f66a18d3d1aea087c6a04d3d844a086469e4d439b4235dc10d8d429b0f0d0c5734d85a9c62efa63cc35118f135be6b78da11aea081c6c24d6fa9e235bc10c8d86a9e308341028d769b5718946c4c049040135f66d58d7d1ade08746c44d7d842208146be4dab9aea36ac1058d84a9df00fc03052b98e824ae2a76c3f9098536d66da8da50702368266bc53319ad53ae2c293be97370d2c1a48345173553a63bd916ca9cf16049df4ba586a60d3c5d254e580825352a71c34d1959538615a81ea83df01040f74db587060e146da54df8dba186431b54dd80865352a6dc4891225536602181e8a9af0d2c5fc54d58c3a07b2a69c6d329814f6e021861b03d937ce29693da9b7337cc6dc8da1043a35da7c6c5450b9138ae2a587749be737cc6d582211ae937ce10c82271af90aee15d8221043e38aa15dcf8d045637ca15cc2bb0a120ae2a68c5470a96023a86ec02d078e437405254cf8c2252a4402869aa99b43bc1ee8035048553161b194c4a99715140e691caa9930f942468472a98f0ce4a4454c583765132a61c0cb240d344e0e583a49a07340c67d848d1a2533de24b8cf699f3122c2478cf899ef124424c8cf69a0712242498d02a983197c34954bf8a7a165c3989190a97b1ae41f9847a882b1054304803507bd4a762a3929ca9771814306876ca97314cc24685b6a96f14cc2de54b589221a9ca5987cd09f214142db935108e152ce48d891d115a463c23884f70b6d4cf635391b90e824cf2081c53f00ea040c0a854b1820216640c454af8a66126448954ad9d023dac1398ff2a957193c3b954a98cca184434b4f459e923c5c3718f44a94f04042764f6791ee23426fec60f0c261efa6f6cdfd043a08441148dec9bfb3d9c111820b1bf93e1e7c394a71ff13d9e7b38deea94f3ddc1378e909f0f3e1c7c582651d593e1e13182691ccd398e7318f871d4a09947f84e63a94e3a241318e62a94f09bc1348f72a94700c4047425784ae3d9473e826f1fa5095ea51825d04ae399aa51d4a31f153d7ea538f5f1cde096c72d4f5f84c23d7aa53cea71f1209647e74a5b94b609741378f6294b739e412b8e64949f293c52d8a3d092e28c252dc49909262922527ca5b146e123c52752b38a5a4aca8b7c52d22dd529624e85c4a9473ab412c8fd2a943392412b8e469f0b3e1475182651fdd3d7e1398f5e9faf3ddc733826d1f313ebe1808f069ef33f5c7ff82531d653d9e10b8f4e9eb73d6c7b38fdd049e3de27b3c25504b63d9a7adcfc31f5e099c7ad549f8c220782705c1b31c1552762a685b6a9371f9c3f48751236152662c185b6a92f160c24b85b6a92b00dc2795493806e00ec27654918b3246429f8d3f10b71523e2c2858318ad523633d867d18ad5056a0a88cca91716142db548982da0632a43c55908e151de48d88ad2371476ea3094772126059c0d48105023e476aa42c27b0649520e26590db0991520621a8022a1b714ec86d547f8cc610e20c8c599020a0642a3ec0b701ad382e0b3818c815f51840574421a172382a057c0af035751840d581a9023e1082a3dd1ef0fd151e605880b7004551de2cc8167031151d60b5816900ee01ac0114187830e15a40c854738f021e82a38d1b123e31f948f887e6a8df430411f546d8a6a16e2a35c491122551260dd9448a8d31e0c489546782e606a29ebd3d7253502e61fa80b908f950be042942ea8cb1d047965265a4ca0c0a96bc58125ad0af63a082bca8bf06cca2f5463897e037aa2fc59f28bd518608d9092a8bf0cec0b3818aa8bb07141d4545b8c6e0184a2cc82b11d1515e2449455884a11d2a29c78b064551462bb87e6a89f04340858b84a59f047c96751b9892a10941f291b8a89b02ec0d454418b1e5102a25c359075151261b180bb035546d628985152369511e1b387e4a88b1afc3845443a3aa31aaa20c4b70b9550fe33c87810f4550f606581a8a877015c20c5439877a3ceaa1bc5e70d2d50d61b287e8917f22fc48850a38222428c94d5433849a0a043c787eaa8631a043d1542f8cae12fc20d5423a85e508c60e542fa85a30bc1a68b98a85b0d3c1a98b86a847508c605542ba85650bca168fb304de39aaa17c24f04ca098c737542d84ae0964740542ba8563dac72b825d1eb150aea158e5504d23d7aa15c25304a2396a7dfcff71d1e09747df527b800e49eaa14c037284f1854879542580120064083542386a22e12a10c0a7033d507e08590a324bd50762a785b88c43188c3108528a82f505c23e541b8b021392a0cc4951161505e143847aa82b228c2265413a6f23162a08c7411227244c2db540f821a04c2a06c3bd09c522de45b910ca817463c2db54098952172a46ac59311a9501e1ff8f3aa80b0d1c088890107194ee625980d8a19b05b49dc43d387a6041486652ed866e4bb2489c913119545be8b793daa807166c3478458a803151c3298416a7ff12e406c53fda26e21229fdc2a70e6d4fe6004808aa3af0b9c8eb48a58a5e) (ReplayFast.packedGroup 6 0x4a46f5411d85920b4408e82acab9307ec16855c78f021dec66855c58ea61fa2ae1d349168d4e962d393a4ab830fc420f5481817e5202adfc4892931517630890f2a1470d4c85153c786762014a2e49af83b226bc9e355bd86a231c2addc615220d43862cc84f3a1c213caadcc33528bb0d64a2e53c190964f02adbc5990af94b7e25686c125bd55c6a7c870a918b231412144a5894a55c23a6c74d27cd49ae3c0926a88c7144c23148c5918a022aadac36527cd56ce38f92dca4d70cc4a184a07a4d61f0a502ca05140e008aad8c77b122502ce1f680b2a5bb124c1de92dd0b6d56be18f82c1051517062d687910b820c92ad6c6810f3d13ce87784f2ab57124c57e55758a7e55d2ad4c35d2b4d0b8e17192a6ab4f07141d255a58492091c0ff44eb8a7613aaad1d4ff0f9d56862c1946cab3f0d44a34559da45a566e8e4946cab33144c28a950699070a645564bb18216482a5d1c3470686320a5cdcb9b17462ec2acbc32f222547fe8ff819cab2b0a6453848f1918223c2838d0712039564e1a591150aba4522851c10d0262428c41f855d22b6454283ec32d222541c678a85c320193b7e83e8edf09be41c27e1cfc31e4156468108f2aa04703f40828022a04341642e1904a9f8740d42e19032860319f43408cce85ff111c80042fd82d6063217dc2fb1faa408c17f903a85f70bf47e782fb1f850bf618082fd2041563e1db84d70a51563633e86eca02f563480b87012039563638287032025562ea53853f258655d294ac5152529015605b81fb00a9562674784df1c81561e08980ecab0b159c2bd8188ab07076c0eb82ceab03146426c82ad059d55fe2cf857b0f5206327fbcfed1fee137c76a405587e20152abec34b068a2e1a5d1c34317454bee24b848b1615019e2678587113d019697d8402800301940008066aaf71a9c3e991ed28a94e960b093a48207529caba810325854aae08c808105d2055a4c1c3770ea6046417492aa930326044c18022932f265c4cc8022aaf3045c0388150aaef01d403492d0aaeb040486f546786de519aab9c0bf25ef129c97b55718d82104aab7c32d052e0e2aab6c5410946171aab5c4ab0b8e144428a847d0af20692a06c58728192e8e1a08345174555a60df94b0a87f162ca1f5433813a50caa0cc52f28314d8e0d89362a5cb044497248b18a5e22c2a95c2f12a552e961a48ba49a0733dc6814cf9892233e2959c5812565533e33294cea3d316748f4555d8b5a5572a82c6132a09559e3bd9156a94b163ca5254c78b3e531a979c59d25e54e7e2a1939ea5a714b42c092d2a19f164c86755098a7254227c6c1c31f194b862c892e0a16306c485854878d4e521c3e855338ef60d2c8b64877860621dc43a9119122e54caa40c48108fe0fd4a40517382ce06bc0c547e78b6a126446888f70de11d363a8874d236245cc3f3486d89aa21b2ab2c48d07ca11c2ab1d0d70b4e1e0489a81610a0222f2867c1c7219d448e0d79122a14f10942c590a6aac305cc2d7878b0b3615f2aafc4252991557626b83b70a961d1c294555b8f0652d2aacc32f287d466e8cd838107063c22a26c1b102ce5132a62c1672989500e26e9402aaaf036c06b8085098555560e293bcaaa714d42988a52a2e307148b893bd867620041d65171876a529c0e285ed0bc6176c39b854b2a9e4ef49c3936522e2054c32d85270ee555462ce818caa9f0cd40e2835907495536a9f8a4b0cfa29928b8c54b101645c2aa5c0810cb555262f485db20f21a54aa3c3b50772167425c845aa77b551c1da94a7137a27644f683310f024ef44f685890bd2176c40591330d2a27a44f09079291a14b44e887a3092e502ea058910a77b1e0417983b5294e27642c480ef03820ee47c689e10a5a152c9de877113ea149c39c874b23f626e44e5834f26f20eb448989d1030a121422d55479002167c19d81c10f8215ec0c655458b3e0632aa1c53d292155063a094aeaa7f1a0433d8a48a0f3167483c54a78b32529aa9ec5390b1a464290dc3b9076e12ac05f847ca2e3486c8b8553b89665472a9cc4b708b554de3cb857ca77b0bcc2a593bcaa2f1e0c3bd8a1ca0f30ed41dc8460a0ef41dc80586d920f1380e259845a919337b4a8b88c91eaa086c7015535876a0edc2a4841c8ec7135c1db87630eae14a2a99c1612a630d44a97c7cf2a5b14240cc552b8caa0902a94c1dd1ebe09c452d5527862e15f27e2d5251f8a099c7d85525849e096c7f3550d8ea65432a91c59f0772135ca90c16d0f1615f2a01c3b5297e2762521c4852802500c519ca430912124c5194a43948612345185403876a0ee4a0154a78a7e529aa8fc7850b5a0ee426b859f02ce15f2a8ec3b5076e020c2a48418aa3312b4a8c551b876a0ee42cd868f08c154661dc83b727b1545e6f68e131ee608247cf5401876a0edca0055158a7a544e2cc84ecaa2314f4276550f8a96135c1db874b2a1b0464294516fa2de066221aca4d14820ef452c40b3816610d423e550b8fe64d7aa60d4c10d2619843f1517f894a45faa84c58d09d9541e0f9836905a1541627483dea6af1cc48de47a58c8a4d5a3cfc79f0a9e1e92a81c67b0dd93e362c98f8caa03457491f54ff8a9e15748a554fd90a253ee48f87d0a9f31aec35a85f2a9ef114c87754f583e60b3a911c3df08b536ee0ed81d9064d231e0e888c68113)))) (q (q (ReplayFast.packedGroup 6 0x5c3621880a2ae17124437653e989ae4fa2b84c25d1f815c1e2c287a2ae0b0ccc1c75703ac4646f4077871f283557b6af688caadff5bfc574472d8f0a1fbc3f186bd0d6e16b426a853f0e5a14a400a83f6ae033d947cc82611ccd0ba608c82e929e95bfe24c8af0adfb1614886558785d2541a152c2a52b0d5bee3bc857723d2580e2ce86730f460cac9ea9602a76f0cac9db56f9817e1284b7bc42d08fd5bd6198867b2de71e042c296432de342d43d156ef8b021382b76c42d2ca2120ab38c7810cf659c2b75c0ef0656063ab74c0a727df10b49f751e78b56479a863c8a721ae15742ac90c6809f10b424d804eadcf03bc93d942501ce04bc0118057006e08eab72c59d0af211829f2c59d01de4f9427156e383fa0a42472c88d11c94e3e216849b271d527642690d7115a232ca4e8472ad8715dc22f84b10af615dcb61818ea3c717cc86291e2809f167402753d9895a4f62b70c3f311b557d6afa845aadbf27044e290b8a64b123499294b899cb12646724cd589223352b6ec69f05195b6e0ac819eadb304040a753538a264d4ab6bc62f0dd14c1e0ba930700455b561dd96d381de138a455c49523721a9c21283e511564ccc2aa850aada3137c2244ce5891a33921f0c60f07c15b3e0b68dbaa9c731e4a718c86ad8b433cb6256cd80ae09029b5c75326d55b2ea738c66ad93260c60c56c7a12a319ab62c4b72aa215e49b856c388c2541601c9504ad830cb4b5fc297071d5af61398f14ad7722148c794b6ad7323e41c756b7893216f2b5ad37918d55acea0f922d0aa2566ab58c48d0d3e5abaa6bc34329ad4b0e27692c323515abe1f294b711965ab6453934aad5747ac2bc9550ad534e6c44256a786860d2c61756a5806e077aaf4d09f0f894dce2509372969f57a45a755f3814e57cab51c111068e0672b50c1db03ae0b4ab4fc0d701be029c242847297470d2c5d1569d8d1e12e4386569b9ece1bba65bc343069632dab4cc20f29c9301614b829318095a5e1c083851e155a568cd8f2280ab01b40918054ad27076c0ec831ead2300dcadd568f8796468ab46c7ef0f0a4862b45c5670fc95a263a9836d272e0b4c13d8328ad0f0f942438404ad0b183c3069190ad07183c34a518b807e462ab40d3fd0f4559feacc8bde917b148c28986571179484e2509212acfb0d348a552238bbe1a528b5c59d2502053c8b5857900ea1774911567982da59e28b5d16b250159ee04080deacf30cd4aa852918b3a15e494890b8acef15e40c65675a8f2035ab39c1e308c159c619887a2acdf12cc027c3cb08b50136027804ca29716148a5559d8b0a5672b36c4b901bd2d26085811116914dc69b8845aacd712dc34e48fd8ba623f2b34c0a70339599e25c845cacbf12e4b2f56658972036ab20c7912c81598e21684a108bd598614982971555597e940947501bd00f61eb803cacbb0a5c1c9565b8cf61e7ab03c4492c0e1e7201ed12f292600f2427c84f033116fe2df86bd095215942b3847b0a461f8a9bec48726f959668bd960cacaf07cc3a9837705a159561e594a6a71755a429f8101294e05ac0b483d7004647dc9c5565381524ac2b28c5170af9593e1e5853b1bc601b420c486d8796436c979886ca19b0dc4866564d8e16105422e564b893a171ab24c16d0af9591e1f28abaa64b4c94467486d87a621b481156458aa2425ab21c5850b71590635f960cac7f0a5ca81563d86963cb2b1dc4bf0e2158e614c8392a56f122495b563786860d1c6055635a94e562c0808035029d31e61a98c78ac670ef46185631865e2aca2e0c5c10af9325e1de8c96ac5f1664080818eac5b0da4956562b8ea60db49cb56298c1e0f62b11c59f2c45589e08c82e902a958862a481bf02020f4cabc94a7076a5882ab7d1112add58961498aa8ac4705b419c818eac4342e4ab454318b160ccca1851778b1645dab0fc423113d587614b958ca1570ce4855561b83e608fab0cc54109461712b0bc75306ee50222e0c7910b825856192866f8cde10e28ffc111014e47fa852c3712149470e29c91c29bc70edc6f155ad866656b2b09c78b064a092434b56118c1e181420b480390064792b07c881072158363a983770fd5582e3a9837727cd50263fc93e68b7f1fe435e84a9281216fc2e25609913e2122b03c3bb0e3e54f2b02c75306ee1fa2b01c331183d58063fc91e4abff044488a55fd884a019a935c58b24d532761a58347193957ee463804110a557e61498392abef162c1998681071a4454485c87f0aba242a503c7850fde281c92255f58af2063aaf9c4a7082522f6042841e89fb109445388bd09fa4a7a666d5f3194e0d2c66655f386860d44677486da17a21b2a9bc5ed0bd20ee4a9b55f1a91a3d0a658c3bd196157be08c82d0a8c7020ca3155eda2b61f4a9aac03b26a90f6e1ed8039030d57ae1ed83d921de00d43048242abd30ef45a8455f8a16157aaf3cdfd07b157960ad925eabc700dc88355e1810a0902aefc03728b9577607382acabb723140398242abb305ac12655d78a72470c9619508abab104489783dc90db0fc443654378bb250daae9d0d90af95746332824cab7b0cec34c4c7f98fe0d441a68c9c98ff33341a98c7ea55f56f4614440f881e4abaae7c16d0f220c92ae6c037020d572e289851505993c8638b87969d9f3b3c7904bf98f021dec5fc4ecf9d9e) (ReplayFast.packedGroup 6 0x2d0c9608b3b21962cf4296915f21d62cc2865c59d02da257c9608b3b0b0a1decaa384b921962cc43a590eb0a662cdcb37856b10d943ae1b4877b0696590c79688cb0a12435c8ad819d0fa2029c34f84692c5a3fec1498b2aa197257caa384b927e24b9429980a7166e036486d83cb00da4bcc81143d5832616c4027837f039e12e40b6859d021614d41ea8c7713d60d2c8d592c129fe240460d8c6106d233948658c69212a232c86b915b033a1f44053869f08d258b47fd829317d9432e1b4954709721674875832b02fe0e34a8888c305aa0b741eb942717da195432843d58a6a042c25c816d0b3a1614b2188cb119a233c86b88a722b644dc8e383d521964d1c077818f06564f948f4805702660b5416e8bef127219543288077284d47a62ce816d13e24b04631874b0b0a551c25c80d9014e065c2ad855d29921e8c3d08c4d0ce61c7c329841b23d21c2c1e6857726ba53e29f2c4b906961dec3e8819d0f461a7c05386732c9a03629a3c5352c86233c8e388cb21ae042cace812f05aa0b7402b80d9014e06741a58bef254f195495350cb8a6a590c465915b097205b42ce90cb01de063c19592ff01e603c49c48c1d136a4b049a353898a6a0b64a0253478a6a590c46691371196456c86b858502160d2c8d5877b0f9e1f44886819d136626dc609873b0d521c8c0559716a5ff510c60a50cb8a6a590c46791c71196435c085959d025e0b6402b8c1d01b20d2cb3443d58a6a590c46791c7119a44dc0859547097205b42ce90cb06d243ac195817f2a22230c1ea871f0e56450c3cf89f10ce653e4385875d0e1943ae0b6818f2d2603bc08280fd025e015c02c50cb8a6a590c46691370b0a551c25c859d2196063c461832b0e3e450c3d08c1d068e53fa865c5352c86233c8e3810b01de041407e959d025e0b6402b89b500b1431e12380a299cb20fc8e390d7119e43aa66cc78b06724562027c04f25fe071459a8535021607143a3879102da16741b8912524224e5c3f98c3d0d3e1b3c61d85852c8619ec61a88cb119a233c4688491226e471c47b95030dd20a543178bdf19b2432c077817f2b3a04bc16a8057290a090266cc8a70ab2431cab280a7186202149dc4cd599aa339466c4cd58932335297fc04f0b62064c1ad81cea5db1fec9fa52b3a31e4464875d46d0aa2497a027d0eb038a2cd461f91ab181a013c19c878b22b230ecb1180ef0a6a042c4e2816d1b7616741b4832301ce0a9c8dd8c37020e425401880370072233446788d1234618ec8e388f7186a506c916812f09221a9c38f82d50f8a19cc84f86e903fa08ac11d8bdea377167426a8731297e04143e2845728ba351a8d5c53502160d4c3a093f129fe1544190463d8a5a425431e9702a1d7013c0c985b1039e16741ac8801237643ac17392eca1d71e2c19c816d06461c6484496228c031d04190404f809e071459a81c5187e14d461e858527e230343a5946d119e471c46691370c76042c3bd859d0b6218044088c3b219603bcace812f05aa43ac61b941b0e3e1dc42a3967f00ba30c2875c74b0a7a1dc438f972ca19705b40c7832b0cf61e8a300c5350b0a4fc4606874b28da233c44b88cd226e042c3bd89c1138a05b42ce84b9258230d430080ef031e5becb01832b08ba44341dd871f26ba230c61b90cb05aa0bac93b8bdf00ba30c432983cd2ae1432e3a585350b0a16c449c8bdf122a30c41f2848d00ba101248ad1610a8e245249cc74b0caa56643b948c38a7a46aa300c4b90a6a16149f88c0d0e9651b446791c7119a44dc46588a721ae042c4e089c50b62567409782d500ae036405381970ab65324618865322c2151c48a841f08360cac1f786009127194c20d449b8a6a567202cd47901b1013e0b6859d0b62064c0e783352e565c7c5398ac3158a2b0408585350b0a590c46588cd119e18ec8e38893153a063c077812f00ba016455b848509222aec216804f27ca2af202cc93f127a24e419a83572d2605b402b805d156e151c02c849b1575016629a9643119a44dc3bd85850b3a10eca5a805908462af41e591a521961182449c74b05ce2b0c3bd8585127e0d5c0b6859d03e6541c44982c90a36148455d8491268e52d4053842325fe0a22449c42d0b561d2c1738357066a05b42ce959903e643acb9782c9047a09043b982a700661854045804f0e6d126e9c783ed09361b3420c8601879a453a213d38912390b6e02e82da80b31dec2c288cf238e232c8ad88cd0a6a042c9a386a7296a02a405587cd084e1cfc39d8059025e03cc078971d0c0101662c2863b0a6a017402c86010e46230c958889301e20f1c27146018b0a44dc31d853525665bbc3ce80f10c024ac2b97d6930c8a193c86293b323c55cb633d879c91871c8439188c2ae57064c2d881cf066a4f74b8f57298c2611629eec80b05ce4f72b8fca7315862b14b8f8ab0ae4f16f42dd85350b0a2d0a359c7950d665942b92c6490edd5c8e085819ca5831b049609650ae4314d4b2152c18aee127c96094bd076e431434684590c121c2ab8fc5850a6a4fc2b28c5ab085a127cb2892c0ae3b1c8c95856d3888e5b4ab8dc58118a15c661498a9cadc70da4b71914eac2705b4b09571781521aac95840b3894e02cab8ad3bf18ed56961b481f328f208ec164824105120a9c30595a4ae270b5416657118d3e540ab87c4911611)) (q (ReplayFast.packedGroup 6 0x59fc9db96e715894b5e296909525ae233438f863b0ee6138c38286ff25f15bae3a5836905a2012416695832cde12c432994010ee6008c9fd83cd25e55b9e02782ed0e9604640df834b2dce14b49fa95072e325c12b73c04f037e2af2b28c59d031e0cac8a1871f0ee61c1437f930ea76f013c0df81c12cfe30fc02781bf03821614b2888cd226e18ec176874b0a9630dc29693b701de4b5c271871f07761dccb5fc7050dfe11729dbc77b05da1d2c08c95830b0a152c2d881552d7e12c4a00891500e201f49db56bf88ca1614b44c59d06d259bc1688007006a07f41fb960308c215c42b58528acff0bb43a581190a960f5ea5381012caa0f5c0aa966f86d2541c16881fb01194cbe584932f15f158f602781bf038258f40b6966982022ad48658ac4aca34254576563dac9a2b14b28963d0a5a2af2b28c7411561593661f8c0d22be30dab22c6c12ca15276465949d114e2412ae6c371272d5676248963eaae319543ba5485a12a232ca21d0d722b61f443e9855d2a59506e38c94058c2a1cda9fac34b10fa2214480915b231e507428153e585d61dca49cc2eb1271396e1368e5aa68f232c2dd52ff81ce573297bc7a504854b06305883c83ef07dc1205277a39204ba861d4292bbe1f126f6c30705a1316e306873690db1dec3d1479b8caa090a377c78b22b10f5626d84d9055504c663990c31831013e3cd83d5032616c4027837f039e0dc48e7813116762d04248874724224e5c5a197270d3e234447b963e8263473c1b8816d0b3a042c62d886d1bda49dc098849121863182098c7912c1a1a7c3a9853506e205b42ce85bd119e235c46891c7110e23dc90882970dde18bc96081312dd60e4a960c2d505ba2fb40f99599047a09043b9928f8066509a93bd211183537b69088c7290db14d4b2188d7110e21b46f6922186665afa6f6c86d0a6a590c46888f711ae221c4669137239e1e441a38ded1826583419982970cf61a7c1c986ed0f3e0b7424c871f17ca38bc621486d821621b41999388a39f1b3cb7c4ded82160d1c43685352c86234447b8371092237b28ddc907118518c631892b09bdb1d1c14b93e490db14d4b2188cb114e16740b685ad0f224fa44f28c190e8e5834199869f0d9e317c6f685592aca312425991bb10da319a8ddc5470f22583436287470a6a590c466863b0b0a1e648dd845d0d2a4ba4302841b0ee6015c16a9276a3771e44b0683bb079a13848bd871f26b937b63c8960d0d9e317c34f874713ca590c4678897119a44dc46588a70b0a16b49f487a30f4219cc38f935d2cb237b42119565189212cc9104ded98be1d1c3c885ad08be11842be8485096603541dd86090c2e143428d8c490ee65a241f2840305d60b046f68bea8f371e6c1ea81930b62013c1bf81cf02da16748e78b4516862d043c5962323762cc48ea8b3b0b56468c21680390afa135496051d58e820d2c35384910fa624748c791192c8a16ea8ddd62301de0ce43c5816d0b3a0da419180e7052e46ec59e8107212a23bc01c88d10e3e468c47b87c5167619cc353970aa39f1e6c027816d021614d49478ce5239e27d463b89f10f160ce4b1180ef25ee5acc0978c1d05aa0b7402b836917de0c8c19281f3054e09243d28240a39f4a3c959891d19ca53fc8ea853502161e6c0c985b1009e0dfc0e7816d23561f4434f86a728865be44ea89d306d231843c583392c460c8c07796b323760b5416e91cf17c94a3e29a810b0f36013c0b6833f068e0d2c4fa8c7713e230743c583392c460c8c07791bb18d6425446791c7245a0b5416e91cf17dd475629a810b0f360f54027816d18ea27a44f28c73069646ac3c583392c46339460c80ef06d248b419182d505ba2fac8dd91cf83e65b9a3cdc5b107aa013c1bf8799102216140c981cf02da16743cd8b4512c2257c5a0877b2a66156ca5a8b3b0b5612848d1842d2df202fc23e845f0d9a144429185172976431422b479b82da16743cd8c5ba7125bac97b479b98b61614a3688cb22b6235c44388cf238e233431d90d70a6a042c2d8837f0f3220442ce843b23aa52141b491cf22963acc0af928f01de05fcace812f09c6506c81e86030f360e1c9a390dca51f05b40c7832b2d7d473e2ce834b251e12642488c4d239e318a947c58528da234447b88d7110e233489b8535251e03bc0bf959d07020e147fc528f82da063c19582970cf61e7c1c986f10e3e0b5494751d5821631d460c834b0ef60da40ce87d1014e1a7cb7c8c5f08d2419c25980d5189238b4b16805d17d5316e2c2946d1196456c466913718b60abc8ea92f725fe31d4077957098b71614a3688cb22b616c41bf879910225014a4293f518d60d2c3bd87d10d3e1a9cb7c8c5aa7eb0da40b6964d06964fd4865564d8b0a51b446791c7119a44dc29a810b13ea27c4ab880ef020a03f4ace812f05aa0b7402b95a517dd55c60b6859d031e230c195871f2cb5521660e834b0ef61f44a21c69f0d4e5be460954058b620dfc3cc881102da31d460c8c670696432c1b493f582fe0ccc81e53e5ae224e5a8f0c60b046247829a3c3ff0fcd4bde29a82d9068e5aca960c42d017e4bdc9b943d5a4c20f528f4c7f30e8e48c43b6865505ed336635f950a87ab33641ea50eba31e590a865c59d031e230c195871f22850f5602781930b620dfc0e784b902da16741ea8b4512be) (q (ReplayFast.packedGroup 6 0x14fcb1081bf2716040a7d7c48b2af53c6e79b8faf1e3503d607180f4add7082410d8fa0add3389c1ff9046adcf151c2a184ccad131b743719086ad07035c07f80fb28f159fe353930aacf31094aad54158b161742885c1e3220e182c20e45d1884a122433c94150b7507be470910b03de17441505579937226d49b64fab9ffe3eac108820f040a41a471695791f2152b69b28081107a08ea96dc36307551eee3dd92daa5174a2c8eb538b837e4e2a446c03f00c3009c03043c78bf6231c1e3888d10a9396ea568e5a8b831e442d685c0880f13ec2838406a9c30834a7056698cda0932b2cc5af02ce4fa2b28c8cb11ae21cc4438303071a0a74b8955078e960baca83530b914e456c985564d86961dec3e8815924bd59160e082e5240958f63a487450be6446cb9256038d7a1e14a8555e98a86164c2e255b58a961dc2ac1d5110e6d55e601981e4aad70124117808e9efb3da47be82111ea106a60b381a8a95b55aca56826304ca3a9aa56d56b1d1609bca56556b84e209cc1338e809cb755ac72d8e5704ea52b272dc26b1cb555ae7ba8e6504d23e22314c629274d1fc63c285910fe21f02aacc59f0f160ce43e15533a9f21c2247dc8f511f6229c8c785bb0b7a153427b8470aa63168c2c19384a96b165c3c287bca95f135426c8736a90b1d4c3f5530b88ee11d4282930aa5db02f497681bd0aca15a423e943b8a4a0692a06c7910fc54fee0058009061a09342f382aca7e70ffc1e353ed869247f4ab35201868248022e6c4c10b994f3e2a187f50b914f263a387f326f54ede1a5819aa75f1e143f686cf26bd4e8e00582aca6d704649a3c74b268d4d763fb8747279d4d1e1769582a67f46c4b2c5339a2ea5a3291ec1610f0648f42de419ba2b6435c0cd532f8ffa4582989d1890ee2181c36652f98b0a16ea951c5852ce14486399853d22412e8e95194f297372e8c5cd52ed837a55aa972c36525d94b5e29696eea5ab0714b3c48bd897e22f28f1c74f26b9475e297940ca3ab1524abc51cd8b0e4ce28ddd0d527d9457e1b493c8a25316ac96a51278b3e4c4a84fc5852a6510860c884209b7716949d14d7b8a6244a26bac58b2ab12c4eb41845a96231d1c3fb95b496134cfc3f44aed9a8e15f2569c3cb07a6436c29d92f301de03f46f1943b025d2b36217867095931cc48d246278a7a189a366c7190e6d189e400873123ad0f5617393ae80fb05848ad90d70f0654c2027c07d219601f40278aed067205b42ce86270b56548c6ba878b23ce13642d58dbb07aa1b34b76462780fa013c0df81c115da2b243138acc959f0d2c3539442959b013c0df81c100fa2b2424f83390f1645645698acf16222c249f98acc959f2b3c8ea8ac4959f2b5c567834b0d4e5212569cb1d15a64fcc5894aed82da1e2c19c8dbb0b3a146428f87490e8a15f4a91909f085e35ea564c49f15ea2524576852d0b024fc4564874b1ae9432e1b892108d9b1b34363911b2bd135ee88d87c48c030444300462785da0ce41b486271af6548a6bac2ed0c4d0f561ea8d239aea0c8a313c11902da1e2c19c8dbb06d20c94168824703f644fcb11449f820213ba03ec04f037e01f456143d78e8e573203ec07d0f220f5c9b586cf093e01f43c883d726d6013c0df874706da046417682d10c4e1a7cb508d230b0a16740b685ad27d209ec192817f2376449c46888f72195449e2dd90952e1d432eb1f90a989222aea24fc04f037e127c56043d79a4601f402781bf093e1d1c48387470f220dc43f58ac10d3e16142ce816d0b5a1e449f486cb215216ec84a849107ae2c22854c8d711a2221c47b90a9068e4882854d59d1599348e02781c115f306fc55a49078d9e573224fd26100f90f5eaba89d3120d01f602781bf038201f41eb804f037e2b121ebc49f1586152c2d8881107ae05b4691834b21522be48af8ab095f31dec2c28acf16262c243a092e5295e029c8598af8a15304048654d23ac9a1614b2a96ff0b76232c9828c0c8ab74c149a3449f8b6220442a5849f0ab60f5e08c874b05da46243b8860707ae348a2adcaf31636475456a449f893e16c4408918905da152c3a587710c0e0464b3f8d2287af04641eb449f8ef616140b69669093e54cc2ad94b515a6457c589449f82da59a4b26407d809e127c027963d023201f40df854b0e960bb48c4967f0ee21924691d3fb239901f602781bf00fa2b0a359c415006a0f7c3098772893f06fc561430f8696449a0cdc19b033a157428142a5a60a2b5203ec04f0a9606fc0b6859d0b0a58f408c874b05da560cb3f92f900fa0a942969095119a18ec18780ef09c6127c631430f85da04643a5816d0b3a0da4166818f061e591463142a594b21acc691407d80fa013cb1e92f9037e59fc176874b0b0a152c15280ef25ae0d2c3bd90a92c8613ec27c85330f9e247488c819d014e2c24216932e854b0bb43a581190a9605b415281552ca25baa854c34b0ef6232c86b915b0a061f44584819d0d3e5ba203ec04f038258f497c81bf2cfe0bb43a581192b0616142a5816d0b3a478c84a88cd226e42a403e8c3ea1534254466863b0a5a16140e0859d01de138c61a849f877610b424f845a80fb1dec2a5811905da05540b682a50e961674b75807d006a580c8549688a3c7289467186b38b5610b424f86b3297a478c324868d2e521dca97cc04f037e) (ReplayFast.packedGroup 6 0x1d1c919878526c21fb439487750f86197c3d255798a965e1aa64c3e5084a5a7a251c08101ad054e0d78115215e054c25180ff01f61a744f089dd26d911d63a3847308ea0f8c34f85290ae6542a34ed6ef0d3a128c07d80ff035e045485789f513e24db2968d57b1be51a7634e94c92af2121496897672eb6547449f5767835e045485780bb12755d6ebb884a2aaf3128c08080fb01fe06bc08a90af2ece128c07d80ff035e0454857923b1be6232c8ad833f26560dbcabc975b247e26f2badc5810a5a1f24bad936d0f0626ea34ec4a301f603fc34e81af022a5e2485754c9894603ec07f869d035e045485794c92f1327544e9936caf0f0bd40ab57698e8251a2a64c48d0946040407d80ff035e045485794c91be65d9e4ec89d726d9532691d81af022a42bc25180ff01f65bbc05388cb114e53242a68559091a14cc19f932b2eb655e4a0889f4a44b1d1c912575ba6564db4abc941113e15aee2a594db8e8e1fccb85876ca5a3272c4e481af09123104bad8ab6a24716042c28c688947128c0d78115215e5bbc05d8ac4894704540d7869d215e02ec55d81af09464b44891948f035e045485780bb24760dbc88f833f02ce06242cc8ab115662af455c87410f0614b4a6d52d182ce4a02891c1af02ce167c0c444a3822a06bc0a984a3215d3ebe05d90ae894702ec55f4477ad760e420a9c4772df6054c63b81af227911de0a981af257612147c68593022a42bc053923b067e202489e89eb13da31cc2518c4b1f5e318435383e508ee22b448d87d10fa61e0c3a08c2d229a306a7d7c1af0b2604548578167018e030cbb344a3895e55b462b8c61084a1a9c7d784750e8222b460d891b229a1f443c18c2c82a706bc2c990c92df63e340c9912313e2128c4eb95750ebe054a891c1af022a42bc2a292d1224603ec07f87990b265bec91d8167031a4db49a3c1670b5e135cb2c830b2a6d4b460d78f8d0a8a04542d7875b2b1e5da2251c1af2576151408a90af014e48ec19f89e5268e26d425180ef02a2034449d44a3890a1d049ac8917123618ec45684a313a63ebc35389cf08ee12bc1f289c88947127425189cf23ae272234ec1af022a032c85741538202070c2c985450d3a054c891803d25a15e162cb84d509de1cc4a5f87bd0072115c9d457838e8e4c5aa28c76d0ee21e9417b4b09a8a22c22bc0c6592ea95dfe3a38e18aefb1d1c3fa9318aef7165c2be5779839a44f2bbbc67310d95dd6019814ea78b0d94179854b27894d0e9a19360aee702ecaea5771822a5d3c07f80fb26d919a60e3976c887319a421c576f81025a0c9b3576d8176519ab07d1c72c1d5dae19f944caed3164c0b381152e9e03040629767a27e0622bb2c1c507595d8e9c7828721655d860b0914aaebf18243b6575d8baa187c39b876ca52b4a540ab575b8b3a059c9b18188aeb34e2cb10958aaeaf148c20c52938af215a42599292aeab151c20f57538b3a59dc230568b8e8e5a2c9e7575183b6075c16453f38bf64fcaba7c1af215d5d361b992108e0f5c2c38350fb86f6032c3f585770af6120c29281ac9b5743ec6d58772a6271d2c176854b2625031e08b80c688130ef429785870b6e4de446780ef112e1022928d2510b715d2e86c86651c660932a04c33f28115d265cb832f170d5d1e0ed81d906515d165c583bd17215d0e26c82acae83112436a8402ae7f10c489f573d81fe0622b9dd66115460a54578573987fe4372968c97b12fe4b42a86c5ad2a19261e0b38989130e42e2b9bc11700955cd6b9a8ee69eb309847ac52238baa488ab9aceff04b2392a968c1c3022e4b42878c1d703b20a320a0c069010605049d346fb8df65c2a150c2e121e20a82b99c8a722b64a7c28287ccae63164c0e385c6ae5f0b9c3a582ccae5b14d4796572b82320b32b25c58f2c955ca624b85baae4f175431287370ee55c96875891087530d8c1d454998a66124c93590b5a16a526243bc78302c20d4443b53c58fee4f12b8fc1f30ca24a3c120539bad520e3a47ec4f927351c9647e8724acaf0bacb2b56519196435c0b08343226a0424b28571d89524b8a892c7470fea4492973d2e70be55c660da914cae27150c3ff85c8ae2320242e4570f8a8617262c981b50b915c2e479878d2a1548062c285352d524802b82d3490f020cbc86b919eae0723ec37656ff86ee4842b7dc7f51f195bbe1bd923aa577151495d557ba616232a9fac87d27ea23e48ad930989f24c22ab7c36f064548f61ba957aa16f55bc91f4071822e01c485b51b785b246da888d111247d04de91e807d1195039609b80e5020d4f2e9e587eaad2f0d2ca219256ad2b44dc436564f8d1a17ca992c53307ca4c92961d12f258544062c6912f2bad4196302876e9ebf1224a4c953111953c76b4a919b2d2e3c726b3c359049935963a387e8858f180c1634a5b8c120f7a163c4df1bc2440439340518a2a0b1c02845df9ace359429440538bbe196a028c0530402014429447159ebe296c13a825f1ca90a8638a82a083df0acc0f74f35a0ca3cd42e1906ca4030b64900540f85b2503a86dc4b307a6436c1e592f301fa593c811543d86c650f2b62c353267959aeb3596c485cb0b94ad4528b8c764a2ab76c783068a1f42aeac1b1215d55ee09080cb02ce06b2976c4ab25d91a76aba94a70c2604042cc853f0386053caea869c8207))))) (q (q (q (ReplayFast.packedGroup 6 0x16f4465915b0f9e1cec3e886a90d56140cbf9923f119e225c1f283af3006249c3fe89a3080b497409984050bf60b7497749a3876a01744d189410caa06c4a038f469c535c4c093800f002e4cac1ba81b1011638a402e9805126d602e5348f3b076a52fc4ea97132aa6168c3b48a37099e0f949a6980994064cac0d889509c5338b471487fd09954d36086934d247d3cee41183b5297e5c4caa985472fea27841da94bf068a1e0c4ea8f3b300624748c790950b7a601e2488a54b00748fcbf98c189e77151c1da83b70ffa290c32985bd083a232c02b915b0f9e140c39c813305aa4582534d2bf08b20ed41db899b14da26e4a5f85312e26298484a88cf11ae471c443980314d21ff479d86530a8e1074bfa80571416043416c81329e770ed44ab81b12a8e10d479d580585d64c32c01c4592d825c3e19f944d12ad4afe4ea84590686461c86b88511196247c93192bf2e1e5fcc530909514b15fce3c186a70fa15c3e8c390d71196498c95f955313c242542de8a572b1f290c52a551f85ba41f295fc9d508b227d48c38851123e0d0c3c187d10d4e4afcbc4893ea57f150c532880911aa2552931c3b5297e27b24dcc3b514b252fc5364769876a297ca5f8a5288b31da422c834302c2452c4f085430fea235449f445988b225fa4a7c127001e008400e8017024a563c4a789812402264a4a7c32f06860584889914b05b2280a3b4c4590e8e16b40938021002e1da40928fa32b1e14f44dc8341129e266452f8a5713b305849eb494f868216b41dc84d70f0a167c2be89e102b625fc9eb89d88ed35bfc4f64459a57e1164a8f8a090e6a255222cd2bf21160be44f09263065e27543b485890f02425446691370f4619cc46b8887257e422c3a3838d067e513404989412fe6151c265845912a635d44a74459876a0ee42ce845881271d1c049526385aa1d1c1bd85ed00420ab493189b8a57f422cc0192be81271fcc04952bfaa3e27b2845c5430fea17223b4c7692e1e1da4c02908b2a3e295a845ca532aa61d1c90096431402232c09097f321160de445385470af6571451a81ad0d3e123495f4769b00a1d1c3f687f30fea295c52a8a532aa60cbc90096431402235cbf988870ed24c344d6963985ba58e2c02d8070fea1d1c29e97f3076a52fcc0258078e8e14f4bf9853d076a52fc2e4980593da26e4c01d20113c160063a5958eafff0cbc03e969f02c22424b2686d910d95ff60b6837caff70d24a3257f98b52548aac7c5a90a86563abfbc1bb264d5fd63a597f38b5e0484ac7517185e645c292ec53324b95fc603c80deafdf5fbc13282591f695fbe741824f1ce15fb61a18cd0afd7165c8c857e9866e1a62bf3d0f7233907be2fc83ff03dd5f962a187f50ed9429e1f283bd214d10ae11a95ba87cf0f941f3842aafc739fc72c824f1cd9500e8c792f89ea7500c7a952f5ac8613e49664e699cd239fc1038e569ea714f497a4df19be2083c7a957e184323e82befc6a72e651ebe2cf96590f5e41e2beec4910d4e4b4290ac6550e213ebe3fe9214837b06f47d791caafb71cc43e0560fac1e04cabeccb9b1e6d5f5e20f841b079e378a7f2c2071fc94c1eb679306afab1d2c1759570afa71d2c32a82eb0ee956ce0d895508ff30deca2645bf8ff216fa3a7c74f054e0b32204c5810a66124cad98408a2ab5e1c8aa57d18fe6582abe7c1b101765992be6c0bd2ba9483e1a4930505b2483aab8c543101255c292bc07d24ad5f2e17383aaaf930cd4ad4c2e72b515f1e29e90deaf8b122c33c877b10da1a9cbe1d733121122fe45f943eae9f0454ba757c1822a02ec0d257bf8b2643228fed1fd0fa15ef61b181a8a61b04843a5930ca603150c44484bb0ca645842c6876f0a464c02bddd493284d4fae0eb81d50479033600a801b019a43c2980c4172eaa184c9f551058a461d149804629a20a18a2032c52f077a121c1f28064ae7b06fc2bc84372e7a062489f806925295ee671882ceaf6f0d741d557b58e9218fc3ba509b8a4e426c043877721755ece0778186a3a7165c29e873123a55ec630393cca7e700ac9f94fa3802e0084092958e9f373e8c10e8f9aaf5f12cc22f53cd8e8e35949e687e4af5b1d1cb858e2aa78b1d1c9e2524b80ba492abd5c37706ca0bdabd4c031020d5e9e0e685cc881f103c3b6521787de588c0a38777083948562cf853d297e1cc427792150eda18249388105242d4e669cc87bca5eb52fc39885971bfa4bd2bd2c1b306c6476abd1d49f21fe1efa8e4d1c9281d5e8630286f30d295e7e59c8681168537862a185c680c704a4014806283df00bc6f040e381c607baa4ac59529295e76339978caf3700cc0ef5799806a4ea2bcbc02708864fca772d7971dca09bc780579784ba096477557958bce1cdabc9d5df030d231e47088c6af23110c57b50e18c2220f48704e49af2239241278e46af2309941298ee4af1f094472448e591ca173a273c83d284e1cdcac184e729255e36bc6978f04da098477f578f9e0a094c78a578d9c96394412a8e48af170204abc5789838e44f2ac3c1192b0d3ebe28a8faeaf0f0d2ca2152bb83864aea190c50109fe0c82bb8c91710921e0c2819134a76b151c3a582eb27695d9e97e8188aeb7408c277549580765252993c0bb264d21963a5854b231221943b8569f869601f41979256aaf70584197884ea467) (ReplayFast.packedGroup 6 0x1d043c19547298a263c24489718b06244a4b6c4bb0a9a2544a6289928ed3162c2c387688977140c2a689e108b30d440b085352296497c86b88511196247c4ea97f3212a16f425d84588a071f244b085e90bc624b44b686d1101653144ac850312c60b9c1ae8a4292db25844b889630a0653144ac4503869e25842a6896f02c204448df83b512e6140ca5f916f12d925c64b089d505ce0d7451f86a712e2202c521c1c5075528fe4b097f712b20d442a6896f06ba1e0c3e8906d122e2004405913712e64a8c4b84a3d8e8e1fdca1a4715aa521c52501d7ef1eda3d841298e5c92c3258449f4427884e48fa4e8c0870cb254d24c8c7f71ac9258616591711389253e1da800f0042007400b8991297e265a491c80b05e65eda2a6c2cb22662712276c6a7214d0f063fa88d485970b2c4b084ed12460f042d4950f222e2822276c923078213b42a682cb129e5bec88b92b914d9253e15785430b523e8c3a392b912e9248e1e085430b5213b42a6816105962754491894f12c63e8c3a391bf12e9253e2a1894f12d628dc496494f865e1e642f485db087610942c5894f12e21a4cbe28d750cf225d448487f51b9a4e924a7c92d06860584c008109065e003c00b880906425f54260896912b6023c243957b222a089471b492387822754491832f0b52543c1da8f8d294e5bec4048a011832282c2c497c51282532c4ff4923878213b42a689d5124624fca6589d092471e040b085a3084a248c0338849212d248e19783b51f1a1fd440494a70b162964be28a5487830f044f044ed87820b2c17c84ed12de24862a185af09ae164c0b385c92e261fd4a9b44ed878213b44f048ed85ae0a641c544ed89da0be42f485ed037244f43cb85932cb12136297850a8a9b27541e08993059625642a68995002e007400780210b52543c4c0834106fe0be42f485e325765bec242899b0da20df4341c6a71e6915364048f8c87830f042a6897e8ba70d14bf9454d93aa0f0434188ed076a24844fa87472aba042489a884d21ae22b446590950a9a174c2dd94bf248a601a2a6c3b50a9a160ca538a57157a29149b0953b0d3e559451a4921868627541e0868311da04dc9df84910976160422c48ed8f021614476897f068605848b689f491db5574084897f0b0a0cbc3c0834302c244d4abd884910ea44dc18282550f451a0e1e082cb13aa25640b088ed0f020cbc2c2909f12ea1d1c34188cb1242435c84b89628d0752e434185ba92430ddcb2848ed85960f044ac816106860ed44b98503297e04dc4b6897522de4844088837712c50f0616583c109da2582341c969090a1244a00897088e71224a9888cb25f10f0616582f913aa17a42f683c10f321e042c287970d3a25d41a281672cb216642ce896d12d614b424484252b7e504448988cb12c614141ba88a708e50f062d782cb05f217a42f683c114da25cc3cb950f141248fc48e918f0ba615fcb2c45d393aa52e451f85bb090a124425d951d16350f0616589d5076a0ebca5f869d124225d44b68783068a14b42c085031be6504448988cb12c61cfc39d915b2fea5fcc3e8854712e21aa44b487fd06ea417c1de83c112d6174c34788ed0d0641aa281c9d5092212ec4b844ed822a557225dc9d5091a12145219401147d11661da8a55297e2992190c4bb28010b2e22c89d50a06280c4fa8345065e1e048db894f05960c840b0914b13c10c8619082dd05aa1e0419791b7129e0d141d78923132625dc29a96431e5a44b446588cf0a121cfc39d871f22b6225c8e38e2f0fa25fcc4c686a9132a10140f986552d990c861a2832f0f02565c1c691491326221427c90ea8597135c281879905f211642d489d50b2654dc0ad8543140627d419787810b460b2c212858b2f8a0c844ca880911aa24d2190c3452ee20c8444f42cb89ae140c3cc82f908b216a44ea85932a6e056c2a18a0313ea0cbc1da85e90bc628f4529898f132212d427686d1132a05e40be82ca94a7565cb2682dd0d4e27a4bea84b51355253e0078021003a005c4a789810e722ec251ec589147a263cacb97ff05ba2924bea89aa947b150c51b8a3d096b150c40484b4947b162449a97ff12a528de0e391ca940717b422c82f90bd2140c3cc8797065e2754b2c857f0b2616642ce8a0314c22964526920114165fd42a3970f148210d48b3937902524c92501c4590bda0be42f485030f321e5cb2c85990b2616741978781076a0d1451e8a53148e46dc50197f50a8e28dc1de83752656060c81b4a5f897e500251ec3450bda0be42f487990f2e59642cc85932aa6167419796432402233489b8a3d24d627fa51ec8d7110e0e3416e88d7110e0e3416a8375261a513449b450393aa116417c85e90bda4afc5348783068a140c4cc879702ce59642bf85930b321674aa98a5f14ae292c84a8489084a232ca088913114e2824282837508e711cc090931c8a074afc281897e93470bac9534503876a52fc534834513aa5c4caa98503123e235c91f97f3134628f45018a370a8e5fd251ec3b5297e4254ac785bc93470ed4a5f97132aa627544d1848d0b79268eb8998088a07208c4ea9713076a52fc53483451e76602c2818a35212a232c8ad923f2fe627f451e932b06ea1ff452181b120ce546c262450393aa0d142468e290a0510161f2848d0809140e1a28783076a52fcb899553091a)) (q (ReplayFast.packedGroup 6 0xa7e6e89522833726544ea82cb130a0b9c1ab835b1336295c4cc833710020e9a002c93f14520b2c4ea800f0042007400b8a5f146611645128005131e26144c684251c0614cc4cd95bf11962334453915b114644dcaaf80a7033626041b4962d052225dc14f8a5913110a7e149829f0ffa266416dc77b28610a7e1da8fff20121f2c1de9431129d066e701899b14be26342c183b503362624ab38999129e1ff4202419b86b229a20a0ca2322e225aa02dc335289500164ea82cb145224fc52f8a3308b228942d189cb137a380c0cd80051442288c51689f907ca14cc08883530e8256fc46590d71176155c94d4005945224fc52f8a33059627542d183af00b629344958a411416160c1f2853302220d1c2db88cb119e435c8f988a7238e241494d80ab0152155c0ae88bb0e7a05044ba82db05b2503c0998029053e001442a881d29aa0a8c15c4141948214cc52685830b6e232c45383b5037e529c21a94c900ae4c9202dca29127e297c51986d313aa016c0a08a3113fa160c2ad41418696275452f8a33076a52dc46588cd22b64edc98288a308da27fc4b18583028214249668a09297e1ff45008405877a4024225826d089105062a594b71196229c86b853313aa0f942d183b509ae178c0cc8557037e529c45d8a010e720ef42048d690282532202dc34b0d521aac1d78535021646aca7f92b319ca16f44ff892713fa247446588cd119e10942c183e52b464edc18788a3112e1cec055815d080a017402d419b9c06297c369819b0a6a042c2ef846f12b616f44658925276d016e58d805b08060efcb8b495b949a2904adf83e51196435c4538905124b029cb16446f821611bc5268a411362160c02e82dd211d11be0858535075e1aac354834b29fe16f448092b319ca232c46688cf123a4edc18788a3112e568c05580a908de11b42a8815d0e76256c4d589a9124a2c6c202805b25620efc201495b85ba289a2efc10b0a6a049c00785db002e288451183e50b0656fc46588cf21ae229c44b8905014e58b44d3808f220e017491c908f0577089c1108dee8337297c00785db0336288451189670a66543c08c82ed2b7e541c46789a7112e441c69e8db900ae18bc91c419b9c06297c00785db002e177c4b48975296e0d2c465819b06d2029cb16895b011e441c14984771ffe3fec38282ba8bbf380c4fa834b0232152c3a583b706d206fc2ef49cb9622202c52f89cb2b72283a4e5c5a307ca14cc4e58a11143e56fc46590d7114e557c053917112ca042c521833f06ba497c4fb85570e8222ea521c5e9003a09341474a2594be38a47018e53144a202c76f83e50a665abc1ac8a4312d63734b2193c71495373608583591196435c4538dcd12093b7e4058a5f1462160c1ac8a4312d24a6446588a728aa37360538a68944b37345188a411442160c51285ba9b9b5abc6e68e371445394e52f8e5288b3297c51982cb13aa1a7c71484591ca7263cb57898c88b3297c22c8a310d3e28cc1658dcd1c6e272c5114e37a96e2896bc388ca88b3297c51989d508b2272e40595b888b31a7c52f8459076a52fca538583144a232c453937d1395289694c92f912e5116634f8a5f0da6289471b88a7119656fc6f9853308b138de34f8a5f0da64df422c86bf22aa2902512ca21144a4df49a88df29c53284450785038a664df445385029c071d1c3f9940c9b9b28449308a4c8f9b160c21294b32e661f3446584f90b6d35064c7867913312c6e97785fb0bee1122534c29114b3202c2f18017066a4f8c9ee82f10401295e2c18d40945328a449f43a990160ea252ac6a70e821f3251ec69f0d4e28f450f4a2994520b2c4de4a358692521a514ca35145227541da83b925aa551c83c859d14aa19cc22d804f090a266c4c489950d4e23ec14b86ec94ab531caa44a538e8226244ca894f06921a9caf68df2949f1654a884a4383960bcc1d54a3f8e8e1fcc98c4a358772135cab0954894531e442d683b909ae05b49d84a2785260e424d6d12b0f45265e0d983a8930f0d044ec49718f060d1435391fc92db12446f988cf112e233445185810a660f9421283bd2e825aba45fc7810b46109445f49618b260ed41dc85e90bb654e434949359f323b0412c8fd88f5f094c7294763aa1250a4a9e454d8a5a4b7222cca5514be28d2165c93f059611644fa89610a9a1ebc3a387f70b5a07141da800f0042178c2ed801727a62c441b294c529820eac17382f12a9a43cc0928fa3040253443b1853d0a8e1dac0838a4f0986232476f89ac8f5f4f4caa442cb8596271225dc3b507721674701445992c2153416582f90f0612ec5138967129214d422c8989230a27e43a0834f1312289c3e489d5001e005c4c387af1446160ca358a2914be28cc4b847af836216bc26b859d2aa21ebca9b4503919656fa22cc961059612ec4b3854d08b2289a25dc9d5001e008400e8017097625b42818935147e0714a62898105ce55541d58997101655242c289952cf2263a49ac94106be24d251fc00f0042007400b836306ba2602281c4bb0a0625b451f893506c616bc1a784d70bc606cc84985271486202c96d82f100a23eac49b4a438976140c4b68a3f126a0d8c0d981a9014e0d3c3a085350f0627544a984910d4e51ac968858524c62af251fc34f0e8214d43c189d5147e53144ca946b0b0a16044a74a3f869e) (q (ReplayFast.packedGroup 6 0x2740628db505e20a7c11e803304810a7e86c83632f7a0274b3481bb053e0cec86c80bb013a59a417883ab0b5e195498686590fee059c849851b0afa15fc2ce82cb18ae30446298c4118aa31646118781069e5502165cab3157e2b0ca4c8ab6853f16bc0b390930b26146c2be41bba2665ef404e824d0cca0d8c065966901760a0486c85af28be059c849851b0a4e15f43f5859d0376202c14f41bb82ce16bc849851b0afa167406580bb059613240dd8bea86433d1419086d90dba3d0a190cf150daa3c4a165c0cb017616bc386870902ce424c28d857d0ca61674262429f954a2abc5538aab1552295c55641bb9e9a3d0436b8f4a81170dec36780cb161243ec3eb93ca80a312442024005800a01444bf400581162714899800481170014165808b0376287c3fa854311aa251a0ddc08b086a27d2045c0050b520b2c0dd808b137a0a7ca918a64853f150c40488d52ff22552045c1bb000a0a7c2d4950f0596275400780170116259450d84b506425f545088a0f134a023c243805d128e1304473408b800a0a7c045834b06d2150c19b87990a8625840e38a372a7e3cca045c1bb000a0a7c1a585a92a1e003c00b8953125a202419097d50116253449b805d06d238b20ddc93f0bd21f242f186d30da2275435380050a865e244b081c7146e06ea14fc0050a860b2c4ea800f0042007400b829f13ee1024502843514160d2c35384490ffe28243bd87d1122e44dc4a08a37286227fa224c8d5128110d68928004881325041d7c543066f1304b98429f86fe001402882cb068e0a7c19b837d075e28749708485081213044a344098596287c4ea85e90bc6286c3688682875f287c1a385a909ae1e64ab3891d2232164ca9b815b25350cde2a185a90e8e1fd47c68fa2853f0014892800500a20a7c19b911713d90cde2a185a91f465fe44b982d912aa071cb988a3711aa17344b0954d090a1d6c7e1429f93ea559c48e9119122e44dc3bd90910aa224fc3cc80050a865cc451b84c12a9a0ccc3d14005800a27820a0c3e51469014600289e1036a0504028913d0a865fd416589d5128e25044aa977d12ae0a7cbdf8952853f559c48d88f70d4e164c2e384852c7d05060288141226625220ddd54d1e91066e2a19710828300144a8805183620144bb6892080a306c416580052eda2862002c93f000a01448ca8140832b0dcca26414185961fe450f405193aa28a449f80050282160c16583b5033601440ca86a71436297c50794b91196456c0d8932713ee0d249ac8a1d297e1ff4a1c8a14832b12242c18425296606543e9834913ee5fd42a396af141d01464ea82cb0912160c21283b5141a06ec02894b30f9a06543e99517067e52fc50a92d1014e06a2028c1bb0b5e135c2f1869f0d4e286c1b1880b0176512496d82910a4e0bc4028419b927e465400241958912160c27c85050b6e4d4494f4141859646545084005927e28a416589d5000a066c0ca8a491422124414f8a4d066e288c0a088cb260a5f244ff41418b7a14d40a043378d4e12441da8acf22aa232c52292f9297e292a14fc9d5149212441658a110e8e0d6c86595cd1446292c34f8404832b28a449f800503360b2c4ea829f13d20cdc24485830b76235c44387470b5a065450e93d326c24844506869f067e0ddc71489f70a8e48d47d189d1134906562f485db0f321a4c33c84890b0610942dd85d1119623344519137089200b40ca8a0d08121a7c35186a5075e1574a1843af891210942c185bb119a228c22491371196435c49485ad075e425c4fb950f2c1a25943bc810b08e61e740cb84d109a6180c0559652832b229c3a385a306ca1fdc51e87e520d651543bc819509f90cde514893f000a27a414f874713aa12241da83b706b6432cae6869f066e19e421a854b2d5e23ec2048a210dd2020c98844358cf212242c183b5076e16ecb5788fb1196233c37686e9114e471c317934b0a0e13dc20489671442151c20e8057010a04cc11389a688131224202c8fb2b390cde3a395cd0d3e0d6c244840514550a7e4f485e90bc61b444ea829f081210d424488fb2c3a1224b5783b5076e28842a3867d066d10d62ed85e90d2d10262ed85e90d2e27543538a2d0b6212241da83b7081229b4408867920fe3d2c26180d50a8e407420e82990cb226c2204c9d50912160c2dd88d111ee0b2c3538a1f076a0edc3cc89b912da29042a3867d052e1bc43178417083a0354a63429f8bd2178c368819b05960a7c50f84350cfa102221ac3590bd2176cbf496130d2510264ea84890b0616ec46688a3084a11341658a1f066a071479582691e290cde83d88fb1e921ba406a9310853f275424485830596295c353829f0b7623ec465930b260a029c5048a1d001e00841ac828f052258b44d7954d052a1bb214fc5b113aa12241da83b7100223ec7a69075210203542618ec30a8e111cb6b841c83370b2c4ea85e90bc6263c4c2899503360d6c368899b14ae1a9c4cc8801053d066e010800f002e00740cd8981059626144c789d5066e10241eb899a881326542448a5714a50cde0cd85e90bc626544ea898f0596261434f86d10b5a1d1c8658d4109120ed41db96af11f6263437485470c5e3e8c041841c833726544ea898f09120b2c4c2819b13120cdc34f840591f6587219bc4892c56266c52b86a7129e37cc46888f72c39) (ReplayFast.packedGroup 6 0x2fba110ca3304423bd41328e5094673b9cb5e8e4a92cb25945194d8f80663684a13876e9b17165c86097bb2fd5360e874876e9ae35eec8c848dd9b062c4c16488dd1ae1360e3a5876f0eea237428a972e9ae31d2c90e82d096374eac3dc8b1a9ad3093c1328e7c9a8335047bb4a33946635a41398f589ad3395c12d8e6a9ab73f147ae82551efd35263c1816106a2499499d4d43919a4a626a0cfc104b23a4269fc405203934f67338f7704a63d9263cc63f223530062eb85d9252e093258dc7290e5e1954a994b13846243a2586d5251f612c2621284fc84cf3f5c13382651d8129b67a18f3907f63cf2074c01301d24e9a534d01d07423c52192c16d06491d4636587512b9929962bc85692ce5297e01b95dd0bb2441a3f2c7470fc929660e58075029d294e2ca853d232113c61ee84f09497072c04094ad0476182c12047d588f611f434f80a72db61f52524c16724d9291624b92a8948745d45104a418f0a1fb43e14a3d8692504251ac791065128ce4b28f751f7a09647454a2d871e21f44428a2ba2b6463c97a4a298dae1b7c78a43118622574a130ca2914563d841308e5c945709cc12d8e7094533ac47c782591fa928960b0834311f20e32510c5470e8e1fcc9374a1d8b3e42aa50dc519217e471250ac2f10f4a1dba508d53d24f2470a4c0c39f073a3c62315c05f0c565392413c981104d283e2ea8d42941b085c5044a0b8e521c72504c0272bf52816bce8e511e0a096477a44198a8e1062500c00528e21b424ffc78d0f1e45eca3d49fd83ae076414549f9894211ea4fbc497216a50fa4fac0812ce926f6b4889bc93db19e467546078a7a181c399876c8b6f5bc42db49e982c259f24f0d6850e12181e304860723212756005808c8d5b376cb1b8b868c6b17dc32e86ad0c6927463a38543273e181c3ba41fd8be607f408e49cba2fa1d7cae249bd83c61854ac141e5806e07924dccb130d3126c6176910e9353048405d81ac934b136cba1498d82da26260e185930311256ea9692cc91fb1e0c1a2838d229223f444248c78f724ba2208c41125d5187613e87ea8ae309b46de43e184224f6a01ac4d50a2e14341f09629006a107a0f3c6190bf2089c0f3442b8c3a07aa0f7c98d1ae207bc6d0898d1ae207bc01989a90ae213542b188c71b2e35242158d9d12b6269411a8d5b2212137c6cd8461088e31424adc98d1ae226a40f789890857136426a85190a1a185421587370f661dd2463c98d218235c20f7c98d1ae226c46c881ef111708dc87441ef9b3226346b889a90a2e1434860841d1116256caef8d9d03de356a445cd491b1609b46cd41ef9a7e26346b889b11b2243046cb83ff1b1608a426a84df03de3004445822d118d26c64c68d71218234fc4d88d99131a35c44d482d51372356c094850d0a36055428b8d97083a0ffc59b49b19a7e26346b889a905aa26e46ad8d49136208c44c690e91ae126e626a84db0a36143401b810702fe055a4d8cd830082009c6c5822505aa26a4094805f104a26c40718d8e9363136426d85190a360ab46f682aa935f00cc11781de935326a46a449ab846e07924d4cd8b04d2364a2fec6150ee5082e2fe820b0c3618da4d3c6050e02196a4d2c4d509b626660a397a8878f0ffc1e349958aea158c0c748c7918e360a4c6cd8b04ca35224c4c5190a1a1dca4adc7b912b5260616f80a492ff010c23494dd12ef216441b80ac92e70ff42218aa50cae2bda4b3c2511d4d097e4b389731cd6097c740497384ea09847d949679d163ef412e8ff292cb2594132826d04a63d8a4b2c9631cca093c73c496384aa099c72a4961a1de5a448c8495b8c1a52ba4abc4d52b6d255629791f492a74edc46549518b3a4dc23f0c5230fc211ea4a7ce991d36110474b494d98d20ef462543198632549a4a4c8110eba1f124a3d5891d092506bf189411ed2094c7ae494184ca09647d849379c925cd21ecc3d927425d7a1e4c3ff07910b1e1a593f4805f00bc16343c780560f1a09bc343026d24b63fe8f52925712ccbf840658b0e0192494c8092601128e0e584a2924f14e48804925aa364ce225dc4bb21b5177e2c785de8a9b160c2a645cd89b61732269c01d09a51da62c1876892431d1cbf249158cbe5e82063c1af018d24163fa968a915700ccab547ef8fde4a82337d21b000910ae019842a8143028433748a58b2a448240ed51900091f5e35497168fa74f8448a47cda1e25b8a0ffd75103fd1e4e2d288aa8d4b159cb6146a3800e576a341c3692b5d178e0d880da839b0734abb45df838e59aa2e8c5352d65173628d958089fb161c45244d380364eea268c5332d6d11ce29a922c88df0d2c63c446d8362061a22ccf671be5112e3a486251c5511260b08585065e5ae221ac1fd05a110263c991e28443099c1368e46807b165401e41bb8376080c14f8221072a06ac1268665073e06ec2048ee31f5a099c7d04409873e3bdc1028f15080b09cc7484221844206ec96d83990356093433284051dc63be410c8efa880b1014773820d1dd1101610282071fce09cc73f42218376080c14f4215844210147be820d042a3dca110c4091f3608641108f9e88133d447a782271ea91016102820b1fc9069e2d7857d0a36069a19bc5d72f290b2e2448b0c83570764004801d013a06aa14fc1e103be175c004824c837706ec1b194612f7a)))) (q (q (ReplayFast.packedGroup 6 0x47b68dc91ed12c14a9e95c8c2c95d32a8c02e8ae894ab456c52a4553891e14dc3a085529143122c45045538d4e0f942a94fdf9b42389a7bdcfdf04ca3dea950c2531c99418600490609e0b1a9c7825069852e2c72164c2d50591418621893709e6341a483085c31e614a7e053946688930d0c22452978b165f12383c7f30e0d3b0e0ea8ec292c709b44b143c98bf60f22524c27d28650ca63c88328941706c452449d18e8a282a4d4c375135124a63fa89d08d6f12d449444d38022134a358d3610d621adcb0180052235485e2a492168faf02ac3eb516b8aca5cf223ac5ad08e90f9e0df916a87670ecc1f352938bc25c9a93fcfe725ed44163a49104a4eb1fccbd647079bda1c1a912c7f3244949beaa3965e81c7084c07144e78c2a139a936c3512ee12d5e6f1841e96532d5c1a18b288ec743043b151e3a59e478a932c1f322be44bca49823a82b31e0c3e88159230d168e14b91fc8a03435c2d185012269498ea0188849f7710947dd51f1876e0ee479d49ff93fe47c28e8c343109d397639884ef0b2e1ff48e8878b1cba1ef2461c731297e1ff49cc44f1918613c20fcc12303f20b3a92ed4ab24352b363388acd0aca49fc8d4525b8a6616e27ddc48725e12fc65f88fbaa4b347dcb3a525786fa2e6c81e52518b2a5eea917c2dd2b2d486e7d595cca4331fcc7c7441987da106276fc3491dbd484e4439638a41b46dc56851e382e60dbc8f151f58d7a542a8f1d74726dd464626a88a50b2a4314973516f891245bca2b517ba8ee5fca6d5c74b0a7a0bac6d5517585ba57e20dbc1b72f8145c626a968521f145be9a885baa273083c7d4512b88fa0012869d0c121a5448624c963ea21f19f4b814bf185b20b745f84f7d8cf23df2880d0f70d2943ee0029478a1e3095443645a38b464e12875c3691e45436e13e903aa1970d2c92b509b892648ba166c309061a0b32258c5230caa12c484d50c797b648fc5ee4fa39f46305a000c5cf28b20002603c293180d42d63a5972aa157166c9c65097b00a3062848c293273541e655892b9150d41d6638923f182d41b61a296c0822f045c0348156a0bf5d145c64ef585b23bd281bc74b2b0d23b688888ec9fd3540484a4fe783ae075411d48b7916e13927f2c63328310e2614983889fab40f41c2902a9fa3163c7e7c49d24e93f3678c83851e6d11de24c84769f8b05bc1554fc38f0a4c7a7e0c21f1ff10ca61b9817306513efe17680050a961fcc3a385ad0ca61d84479922509b20aa40098113274d3eee7dd8b469f7b44e4b214fbb85ae2cba7d9d4bb0b221cbc3de4fab8d9e00148bd438985ae0e227d2d1b126bd3e8e16b8be89f3f0b5c5f54f9b868e04444274f8f8b5a46249b5950f06ee5ec47a34f81ace24834b604f7f817a484a7bec4970dd9210e16c8843281d3dd638585c30e113dce3c191fc8a132204284925a9edb2424436489da52605d2422c8451139344e1ac8d129ec7045c0ab4d2f8d0219f46974f618e8e3d76a5d94c09eb302fc86c828e9eab15dc2bc83228fab05843c183510fa93d4e0e282e70fee0d861b083aa8e4b0d1419787249ea305847a6c35122953d1e176874b2b693d162b3857708b53d0e3fe93809e83020caa54207840e08520bbc43102ee02c486346878d0e593a258c4b1010e5e022fec60b0bf93bee25c8efa9e77120c0024f35a8062442782c49126153bee34787fd23d61c4490c842f18f11fae3a387ea9df33fe41d18f0a9deb0d2429a838d236e153cb544ee983823cba771c1af1e5d0f062a183c08e4b1dec2c28535225a590c79688cb119a1cec39f915b226e1f4443685ff0cba1c9276fd15705b249622a9d3330aa64cda450c6a70ef6162c33c84252e662284484960692c30d44bf944f3814215f20dcd49312c256ec27941518a8a06e408a8150902707640ed88128e2717ac2ee87129d870764a1546b98d725b8274dc493296d3a667138f8b0446414a74bd11b0f7d39be0d88e6e9cf711144a74e798a6a4942737c6c1017a12b423f88db0af250ea735c0050b564fa229fc53f028e4b0a732c1cb05de4d9272ec68b0d1e52fc8e2803924e24ea272bd45d284e1efa72ac0410c36516a729c0f727b5392628885130c5939067208dd7025239fa193c78b064d38a610f8ff92e123a4270dcfbb1d1209747f84d4b9fda3a1412e8fb6907320e414d4a0d84a609a47e6423387fe283210fcd4b1fa609a473e42079c36087c11982071fd208147d24207840e5f8270dcf811eee08941068dfb04663d5a701c21f1f023ddc1128dfa843f087c70d82191c2d087e10f93ac9bdb0edc1dc847b0009376e6ed8ded1cfe09ac74d4ded84ea09a47f34ddb9fbe3a5413690289ba30edc1dc8005095a4cd263fd6690f852e7e63f8b9f17560d3c5e946418d7619043874dcd9b1a1c3a6dcc09d01b53696386828101b525562c38954969f2d3c5a64d9581ee10aa6c6c6c1000a53e26a9c5a32bf9353e7df8d4f1d56094c7e84d4f84d2094473d4d4b84a60944756496792ce36946a7825d1b19259e4b38d9504d2352a4b3c25304a2354a12fc25f1b72373412989669b9b36e47e782691cf136e6135826d04aa39ba6adcd5b28b9367626a977a9b37077c6adc03301ad2c366ad8b0c9b33152cbda911b2c7a56d26cbc35d2f95364e019945c961b2c347b44d9183be5a9452c4a33a356) (q (ReplayFast.packedGroup 6 0x5f545d6440d8b2622248f28f8d2faa0244713840d14dd103e0669617077d1036547805d150903360669257152e10f2066c3bf0b2622248f28f8d1e5e16fc35f80050a8635949b0833f081e1034066970b29b64da47ba871f05aa19cc1c6887d10fe435c89b879f169244d4572440d881e1afc6b2833f26c2416c3e486d314f21034101865520a6248430c86350e3e2b64a798849226e1e7c61e440f8d7e359419f85430b7e2a3454580050d7e24c454893612e16536c9b4871f05aa0e3443f913722ee2a62206c09115d2389a1dfcf2f157e06fc5c9840f081a333481e8ff9044a2fa43a5865505d65f4c9d581f327d6194428a82410c2a53d406a87191b9908963a583bf20564584112820d043222aa207cf2f157e06fc61c960b103a1d1c5c9924522f21afc9f38779067e2a6c1c6840f10fe285c65c8ccb226e5c2c2c587a30ce6511254dc6bf103a0b545f8865527564faca22870f0c1a03540fb91b0881f058488a911302222d1a206d257152e2ee21dfc2c5077e3ea2174c40d081e3cbc0e283d522660ba24f6cd2d077a342a207d1331725103658881fa877f0844102820f20a63f7c7c541fb877e07ec206840f2f1227b454d8ac114e62acc085829712b52a6ebc48ab4952f0df4a71903c93db5e24543495b82c2474221ecbbf06fa2e745d2903c881f103c5c98ccd167e30e4614810b02c2213c14b8c6c881f167c3c2936114821f0432f872f0d2d10365e8840f087a1032499d2b9183110f61ae903d255e2e4a206cf2f038a2e4c174cc7118524ae456841fb9f1a10f477483bf1b8637142cf854b1266333481e837d02324daca87874b1e8e462417685290e521cbc310911b24aa1f0c87b816b21aa0ba4167865b03f6103489f90ba9267152c6e18dc517722eac5e98345207a0df408c8f4723122a5439786211e8206fc850443d9f1a0efc2cf854b26c21d1c3c287c30f8252ec39489dd1f55103e9e983bf887a0efc7c6895b037e3ab40c380ff18a61d1c2a5893320b21114223904d208e1ddc207495ba5b64164499c54b1ec110f61df8f8d087a226e0df8f2e887b332458a43bf9e5e0efc44d81c9038a2a521dfc89b077e10f479748c18d324baa21ec1c9038a2c5c0e28b15038a2b840e28dc11606162c33c943f20b224249d28747298252ec30796e7208e10f4826489b9e5e230444d81c71725230679788c111360efc0e3893312b62d4c5ba8b73068635d481e890921ae0ddcae1495b98da256c6658343222640f416c83771935256e33c9059125e1d1ca60860d0c1e52ec82395430a8e32c4661493399722d941a19113207a0b641bb8c90925f35d49fe91869183226c460842b1771230644d83bf0856370466d8ceb19da329c4f6858b287e41644848747274a53043078ead087e411a44dc3bf1a7223044978b951a722e3444d8b96925f24bc4998343185524ce615903d1682444c16c8932925f24bc44d8ac292670ddc60c492f925e0d0c56e492fa07a2b7453e911305b20ddc56548c19a7230cc5788af3113719e482c87470a863d721dfcbcf077e071c797442b8a8623521dfcf6d179e0efc2158bd716951a861a28a8a88570efc5468af506a22b621dfcb29207a0df41df8a97085634745bd8d3b19a253ccae3858b2d0110ae82c85931b86371462a842b16aa333c65485430e962424a5d90d72bca43e2215c07d121232a463943bfa07a0df41578b291ff2256c546829917762a4454c8a9b126624bc5478a6f150a32a43bd84950a6e07cc48489111f52456c44d87cf0fa2141439d873f0dba1a84215840310aa0efc460495b96ba256c5838b1f15ce2a0c6ba93fd29e5256e82c85931b86371455c8ac30ef632a448490d722b6256c3e7815b0e72150ca5d90f897770a642c99619276a2abc14c8c83154e4a5c5524b5d977633846568b5d19ea34dca794bbb95d62eec4848af31953162c4364bbb80fa2b625d6c0911c4e2ba453c4b2996522eec5d64b299ff240f41be8b29152e2bc46548d1d16f634ec668911329e60b5442485430e961dc489b871f22ed32a65718ff902c21e0c936887504aa0c12594c6d920b609fc12a8fd296472ca45918b4b95160d1454d4b2395d22c8a594cb4b29ae32dc1a5805d16512d2e5748b5d06a22d2a5ebc34b1b0d2eb65d68ca92fda33ca5ddcbbb152219e454c4bbb977619e46558c7697774aa46708343197d2eb65dd8bd7068a2eb2654c34b06a232a2655c351069632aa954c34b06a23282455ce271f1622ac7d44f6d97a22f3a69bd3fd287d2f460e48f2e979f2f449758bcf1a6b07147974bcf8ce62f3c664cae116322c5c54a92a916052f3e69b8d1719922f3c69a858b00fa3db2978c1612c114bae68c9058a5b72c5c58186791629346696d8d350cfa346269cc1cf1e5d2f4634c905925b62f424f6c9ed19b52f465ba8bd11a6a33b469c8ccb199a461c865878310a21b64a7d52e78bb2179c34a466d8cda1e5a96ec46121b25e32954d43f00fa242222bc60f08ad3bae1328eea88af115c95452db8cf61a0468b4f57ad0a4402678c20f1ead337e1798d1290cb5e6c0ef8037029d112e225886496f3435ca1044358eaa10d25b4cb6916f21a045b34b698cf619f45b44cdd99ba19ec33e8cde99bb33c43408cdca5a358cc61952bf9cb650acb4290e6a55343dc34b4b098cfa2c22300c3530c01) (ReplayFast.packedGroup 6 0x20242a1832b1586071c51b973109561a645cb829702160d2cb4b884f0d4e157468a91b70cfa32541b48f32961731dc2a18af5160e164c5858de11586433c51b84ab185a0d145918bc7179645ec5e64b23a30e214448f85d318c12c2e0e38ac2960f20246394af58ffe2d0a579c10b12b52bc6053972295df16943a093152acd2bae878830495d3401c2238e8e95cf477456a4ad98b16314245bc589116d2a3624b8aea918323045464a9b8a262782165c2cb16290f2601583c88a47144429194ba90631b3c00281d91061121e6818d091a2e121c69240eb81d60aa254bd6492e952a368248e1f07fe40fa174ccf705d12a2e1298ea295071674afa4a7982ce5ff253bc3b7077244aa538c01127f128c62cf9520945f5514a6395d8942f35e46d182651aa128262cf93d10f811f867218ea109be3aaa23dc47b0fc20fcc9e14225a3de0892500c60d20c908260b3954483d73b9472640f7841207ac7ce404b81ee5a62023c047009527b601995ba841307ac1048f6a8f8f159c3e349978ace4c8a4bbc56926fd24c601b818691d31674b3148e58c16440a2f6c59d23cd03d62f683b91f5603d2460c8c12082100470e48c187f60ff4710488f8a265d5a262c3f30989209e3058826906309fc4ff45399a5e31420dcc539037120b60e082f30759103e04b840e84130824706414b829604f429448278d9e00140ec827f279920762f0975c8def05140e746f3a59e42ba044c0330111194601d84608c6b071ca2042258c5a4f0a10fc169020d07ae6f8821b040a37fa07ac3b71e75033609480f480c30894030408d808a023204ac147294501867fc80cd0876389c7c381eb012a4134756821f00c2414c11484010c6a3b3413c8a091f5118d60138097104e2232030ce27019a3fe47c381eb012a41347568027043e10ec5898fa90082083c31a905b0de624541408ecd01b2025c0528831105a20a44198061015a123c24692e1162918d61078041019a3ab4013843b0dbe5a6442a885911c20b7c415885d014a018414d809707fa3b34823827d03c608dc7ea40958c220754066843b08a6411c756821f0056199404a905b0dee0a04766803f012e0294418882d111e20cc9f990530c3e02b4232827f1401025633280cd1d5a114c823802b08aa10ec31a90530e0246745898fa90082083cb4c885510b20b7c41580a500be0254ae8878b0f8250a476d81290ec240aa0f6c20f03d918de4c38c188c6b1b7431a461b8dce394a2fbcf67292d133637b934085970b2c58240cd819a411c0f58f87096300eca2e40cd9d5a03347c380331ff209b4a2e9058850b025c25840cd877603347568e271ff23e1c13690591f8252a436982850836195ca4f40cd819a08960f58d931f0d034604b83e1008625da046c0d10119033630d80cd209a389c7fc8ead04da416411286d3050b1c0437b90530c6a416a112cead1ff209b482c8f872952087a066c4cd1d5a389c066848501b2037c0e281b1037e17dc30d86d3090a3fe41fe844319a62f045af938919120a14112905304522394bcb4225946228bc37986552e162ffc67f8225069640f2142cff90e1a4854142913917fd17de05f8d02899b3fe47568e27019a16c40f585f7209a133438086f70da6414c82d861b0c6b08a41298fd3004e0ffc2fd94df1caa23a47d4882b111a09e476645f79d5a17dc30dd04721de3e1a1dfc3bf092e56aa2fbc3fd2f2112c61fd84430bf64372207c5f7088e5ce21dfcb0509322bda0f5d059077e3fe2066c1eb019a3fe410f8ff90b2605b412483bf20b2063c7c394290c2246f434d43bf84da3ab2105d05904e63ab20fdc60924f2063a0f5c3bf081e07ec1df80cd09620d7c57781eb2c4a3fe20f5d4c3055e1b4c10181f31f5218d41fc865720a6186c0f5885b10f6082c31b8f8b0bf643048234635898a18d482644b183f60efc066899718720dbc81e90a5182e0d24638425784f2095a1dfc0cd03f620748528ff918720efc1b4903d1faa0bac258834b180d12c61498b82877f30e42588b930ca223041df902b11372cfc16c8c16877f42941df82d5071a21f46389305182d194644d8650918306fc04082f526a64dea455c085285e195ca37481d819a07ec69a84b182da371440e8d3909620da4b4982ed0a964624a8797b50c92453a258ca95103a34e4852816d11560bd49ba937b096258bcaf59047118224c46488c97191924c69e088b318a64dd417a937b09621c7c6328955188d23064f68d1a9157207454a90a515a22c645778aa902221d0416b9592903b42941ac903d17264f745688353163110f631d895483f707ec06643bf993a33bc1a98c8483f7370c6e2912711810336066843d019a103c06681fb077e0dd481e899715de31c41a28c28877f07ec066881d077e3cbc0d98c38903b3b8c066465197e2493a0fdc0cd012607ea31acb031616121c57d44c9add2414a0fdc0cd03f610f60da8f2e85d333e468084951a2107ee0fd82e9081e03320fdc0cd03f6103e0d88f2e881b125458141fb811607ec065974f247a30e41dfcb3f15c231c43c1920c8117059c04542e9962a132482692fb160507ee0d98f2e819b07ec17483bf0b263e348f28889019a103c206843d2faa02447138b23207a18d43288adb00ba2a82328d11305ba2a7231aca77150629c411290ca887b164c44491e51f1a))) (q (ReplayFast.packedGroup 6 0x6f63ff880d067a04540b68015038e164c40483391bc2062401884ab037a1a642d48259054b041c26d84f32f1909662d484d50ec613cc4b241bd977e00520a8c67b0d022f2208dd2810af24a440068950802b1ffc00a40878f060c1200ac2a5002a070c2c980872ada1514b25880902364aec08a832b02da52c434c8411037a0544560867b14a224248ad956716b906f600a8087022a070c2c9956d0379021e406833d002a4aec08a880904b2131c043811b0b2616a40b686992cc25e6c257814712ca0c2418684f3216a14246d344af931a005212cc259054b203419e4259802a4aec0b680051012164c08a85a915820a5c4c682a506120c2c257825912c912be01881d52f361bcc037973e84b3113caef857d03de353412c8d72854b005440482a5022a070c25781bd02364aec0b68509158226342c985a9052e21dc6d3844f2bbe15f41898a0290ef0a5c33d8ffc8de74304a2e84608a130d2c1a48b84854b00540e184af1012046c08a832b02a206f63a58119223e0bb4018966e82a32bd463982a5172d046e0a980159012005408d8593022a0cac56181bd16660d14590969f00fa21dc95c887d053a0e3416a8b412b2a2ca45858a7523be0324bb1849d02a106f6561877b1012150c00a811b022a015c19591b7036e142416a82dd150e2b045598ab1153a35243348b0715ce1d2c14e85c3085a477ca7a8525282d05462168b9c802b1bcc08a8593036a0054996956d095e0cac0a881bd26562d220a8c77b02a11bce08d832b15ca2d0a08dcac310120cac08d834b14e6042c4858ac082372a1c1958b4b036a04542c98015265a5c641958c7302362c7c5a1411b852e046c591838a82370d2460d40458312046cbd4401582ce005400b9766802b059cbb38a71000e005402286f28a1349241c6850922912e76990845a96ab51e406d4a518ef650c45d64115973a1ffc8998115187a2f3c52890cf022a44cc0e387f51012164c6f0848509560cac5a38bab0cf2164c2d4833d0d321d8c0b68b5497572f3c08a913318652d1e61e8c33175630fc6188c35168e429a5d5cce90ef62eaa27ec58b23ae13f44598559121e1e8a5e7ca51177f071c5ddc593096e37825d5cce918a22eac6714bad90da16246284bab8d4e5f0c5b94ba58b4a4d325cec115101244cc61d4b7ba1b2093423085d726ed2d565028d6b09e52d1e3538c349613379c78982231dcd11be2378d85190d29468998115156928de26a8f5688df11bc51b484d899e213251bcba51739242e33d82972442213c2a8890a8d430dd460c41b786961a8208aca51038e06dc08a88090fea150c51b8c7518b219e43cc8699052e3c52528c1b70fea2b12279c31309e506de08a88090656150c52881b7038e5cc451b84ab16aa0a5c58490a127da2d22584d76d052e2c241a58b4696ab150cb9884ab146e433c0e3877b18aa317c62494311212229ca6441b794a2045419581b7169706d40a9914d169506de0db8b6516a92dce33c8ca896cb070c8504b558656202408a8b5395822a1c539834b052e19ec085838f109e21fc2a896948b471dec2d14b478ef60e3c8fe887d10fe1a9c86b9137171e2cec92f867b0aa221b22d1ca8715760d2c35385a2836f29440b681151012150c2c9832b168e2d4cab6964b169606dc5aa4b5d981e30449628c1496ab2adc5588ab9157a14bcab383bd239a245a5a9c32b16a52d1e5a98ac1169606dc5a34b5383862d2e0de8ab09693304494b8c12968f2a1c55d9297168e12bc55c4b47956e2ac455e83e5099e14bc6dd4b29a4da44dca1f8a7c96175a7c43b9595053a29fc53a82eb03e6174c3a582cf123a042488c913496132e3c94b8b8c960f19a4b258ab3150e2b9e9369137287e2ae2531d137195129461bf81150f320cf2334cab31576174c48e911914e64cec54341bd8ef646dc53941b7aaea04043af814e82a32c2c5a0414186e228d208ac7ff037a164cb7d88090282054491d974f01fe03ec9a3811514d64db208ad6fb0b2648ec9a3815101f603fc0e181152af25d3c2a2934f02ce4aec2428669036e029c19f82d50656320c1c5887d2cfe4db40658a508cd3054407d80ff2e9e298c9b64141837a2024b7d8c7318ee070c85092bb090a0cac334816d15ea050416a814f01de04045cb82a52996433c2558ae71932324c6478b0919290a9614b8ad5071e4c1443e414195ea0a5c95d84850386164c152838b2996433c25594b102812bd61a4834b1741050643f81410d4e3454682928b1a410a9654c829706960e2c152887c8cd3070c8508b970cd24a9c56a4669a576532c86784ab0cd22b9e6308c572d8a312a334cc81192a324c8f68c8e837b1ffc57a8809160e06f463987f50cd1050643e8883114e456c47b961d1a2a33f40a08c928cd306d48a68b1f0cd22b9a58fc2d918352b9e14b832b07262c7c43e8593036a37842429467014e032c5734b239bc21214ab6929f10fa2b9eb3f8b0e837b2c1c57a8b230fea164c0b381b506562b9c86792ed037a5dac5948d0f0a6e06240778843168d2ca61958b29169221f4b1c838d05b22fb4c028c1a9693229c8ad85d3196a46e465e4ae786562b9a5a3d1dd193d2ca66608783236e477464a4ae7963e2b965728783236e2b9a591cb0715ea20241958ccf0fea34ec3c18b0ba36e477460c4b078fea2bd45838b0b18ee) (q (ReplayFast.packedGroup 6 0x306207ac5db01e927b6b4889ed029d1ac61e284e28c7f152c35887472c0648c431f876c91931d9c4644acd8b6a1264319969a9303260477c4a9b8daa403a486c3a3048513d61dd890c839b073427a89f691632a6c24b88b095372d9c2488b6294e3194cb1d4419894e106252aca55119529ae24b8f3494cf122cbef40e98ade03a2528c0152b21292e00a9020890f0ba424341b98b1a06e2044c22f011128ae17690b48bbf00542ef49d18f0e27423f8c0150fe118fe31f8fbe8fa71ff458d46b78d6e1f4a280c1610a01286e2eb8acc91bb0b9c46e49cb86ee272a4fec5eb22d51f368f887cc87cf4e1c1f348ed868a23b210bc2171ca926363fe8d9881d3136c07449518a3e286a461c7492525165e2cb88c29253160c8b742ef85de292a493c7a50ee52356065800526d91e563ca93b2917f50acae88e5a916312245b642c786960b1a44ad2d9247d21de0b381b1031110161038d891c05099e7eb8267080a29a2422c2671a7e3f5a3fdc74d10d91eee6a08d691a791d5e25c870d0e1e18fc343474d921228ac48842739cfa09cc7b246f38d823d6496f46c39016365a163c87d058e435c8ad85510a9e54ba338d2b3110a0e3a334c79f0e3e4872150c2d91b51043e18184fb021e0a8421e46359dae401426f901a8b9714b466b424b849619c22dfc5810cf65bc484a455fa2624a8a284c5851f7910f62c2843c8767126431983b3080512766f98f672a0511be23785c9000910febe685251efd10f6b92947287b316149518491281507362c588be837b5e747a541bb8d7e0d944fe87fb0d7e4b941b293e713fe159c54d41b78a6a27da092c279037500568998125036e06f43c28593002a14240e685430e8e57a4215913d26c23ecc263817b099a1b0c3648e6b231a24ec88d41cda48606da092c1bd002a10f42848543039a30cc09281b71ec230f461d86790e8e150c1ec8c3725a241ca21ec015085606f4af481250a12131c0db85930e8e1354894833c839b10f40de85bf039a157c0db8747002a14242a183d9085657a409284c71ec2164c7c6849d0b9619e47608dcf20e644a421f8b4f1aea558c48445cb802a3e345a045c98d9e581224ec43d002a06f424e443d802a150c0db85c908560cac49f843c8b7f00542158ac28abf06f400a85430b9214245cb81b70e8e0f640928f61171a2e5433c974520e5142600a842b156a164c00a9619000a150c0db85c908563e341958a73087b2a1c05a8508824b00542158ab5036e16fc00280150b2622249e7817f0a8617243a38f8d037a16a421e84d50c0e544c8e195d7124e1cac003800d001623cc3a68775024a5eaa21ec015036e10acaf48593111206f42a185c915722adc7c6832b157a16fc00287471276172c37d95711242502416a871f087a0e32257c0df1b4225920dbd133036d12a69038fc48823121445841b78a86005446a8ac5095e44f40bf817b0672150c00a85c91f1a104455a84ef157a161c97084850a8600542d4832b036e12a4560867d052e0e3c43f8883114623dc378862f0abe0df46e38edd20d61ee43dd906f08465b422afc74b0eda1ee480e44a989de2af49709229095218d45398587099e14c42d28a8715762adc5598ab1289e058421283e50f061d042af4635a5c248a425497d50b9729cc5438abb156e2a7408583bd05ba01742d140cd8052033221ec43d10fd12be25780151f1a29ca2d1c537108a5a1a257c411095e2ad456280150a861724093832b16a62b0a257cac5156a00542a185c9065612ba27ec34b150d12be561877b236e2ac454397d50696042c54e82dd2bed049687797d30caa08fc09294cd0eae18a224ecf8d167110460de8ab8854b1d2c08c82ed206e0da422582d0837b00547c680150c6a44cc55a8a73002a150c2e495e9093a12d41528339082224ec0de42a5854a0054af4849d000a0cac25784fd0a1324ec559911305aa0b64494846f156113f600a85430b922a1a257c0150a86172425a832b2f060cfc5618ac1150e042c4854411958a19a456042a5802a12d4af4849d158600542a185c9158a0a9456041bd8a861d1c00a87851f664d8489e817b2bd2104400285a926863eac8c684d9037910462c780150b521042237c37713fd104624e842d294a172c286817b0f763f3a152c32b0b4509665cd846e837b113c3dd4115868a3dca00ac7f5054a433c0e381bd0f32164c40681150b5210444048de10a8612ac12c82a5101a06f42c981c71012378425584850822433c00a832b0f322d1c61d4411977e0a9600a880d156907362c48ad8837b1ffc4068c3d002b164c08a832b002a202420881c7219e06f43fa87ff0a8619bc6f091cb090a12ac15284af00ea562c28481cd01de316433c8c4d09fa31aa0e6c9f10399142686780752b1619bc02b8d0d14ce34c468e8d29039a16241de852f01de138c44a9686895f00540de87f516890a9633790cf00ae12bc6878a6b16fa347c0e6808101de04046048d330c6622c2022c167008a57520dec8090b5210440e38543239606f43cc8115101a164c8678de109560a9412cd2c302fa45c412c833c854b049c3cc833d0d3205b40c480310549046e940811b0af2001c4a841bd802a1fd40de44f386722e5a257c7f50ffe34ea208c7f5002a2b120dec7ff18ed00563ff8809002a06f408a94cb0102071c34c979b0441) (ReplayFast.packedGroup 6 0x27d40a98b9301fe03ec1a581bf13ba2fa47d18293000a51e406b81471fc10e26196911107110ee60df94c6876b152cb7f83b5298e0ede00293610e8e1fb43c290f5268627448c694bb1f550ed6002936124221d1c3f687850a964ad49b3863f26860a1c365918d0eda52ec7a08861277238d2172c005002a20d40c380ff2171056608883470a5a2ffa08dc005037e27ac08d938b2aea529c2cc81012c4258d43b090ef0a7e4d9c10d8bec8237056417280f5187a054c5cb81bf023631cc1768c1b068e0bd45f6829905aa47fc06b42e5800a03d461e8153172e046c63982ed18360d1c17a8bed05320b544f5808300d201d40a38c4b2172262423b8c6e82b3001407a8c3d037e046c639854b022e05645f682991e12357c6ae82d718360464850874b23f61acc2948c4b1e1e18cc4a68f1318ae18841f383f682b300140df89eb2edd046e0df97a718de046c5f6936702020564b3d411b800a06fc4f5820302364e2caba94a70b325884b1a81e30ec214fc10d411b837e518c00280f5187a06fcbd38c6f02b227ac172859d02350b966258c5709260a4c7884159a24631a424284bf097212b46f98c4b18ae318446583bd264a229c02b94c881eb0bcc04ac005012a0b9460d89eb0322054c5cb95a72eca553c19f8365185a31dc07a880d18dd03d691f891d1232245c3a08783022231a426785a7224614b4489850b090a067c1f1846718c10256002833b012a591460d8153172e0cd461689eb278a4ae463b4095800a054c19d8b97002a31bc19a8c2d13d6448c9e29714804300140e08e6501025a0a00ec53502160d1c16c8ce50265005e2fb8f7c801f059c0da8834800b02544e28159000a24fc1da8c99001e17a4010801d0bb6005c34b90f31b6a2812002c1590be224fc07a8095076a19bc64c80050b560ee42f484d70bb628c4349954d10223d2a0acc5f1001e24fc01086a314ee121400283b70772120c34f80f52ae61da41da8c990bd2176c0d881bf02f6060c0ac8e6b0626207a3b4c93f076a32642f485db0d2e219a0acc66f12d61da40ac896f12b225a471b897482b319bc4a98993143229841a5815892a74a6446590d722b6254c4c296ed1335254e4a99187143d25ae04a893f076a19bc5118a4712d629344a9898e90cf025449f83b50cde326400285ab001e0ee426b80210be2007400b825f1b6a03d4518954d1022407482c82691d81025664c893f076a17a42ed8697038a001400783b9004217c400e801710ce36d4ab986a32a9e0cd406b82f1012a061a133c2670441327670a8c9b87fe4012337c66f127d32666e8893e92a714d41a592b329fe24743e8869f1bda47c424280a712a616f264bc5932e39249e3bd94fc91a70a0412f48bba47a073a433c00f0bb643cc4b24835802a4cc2133c3a104cd207e879869712c9205e78092a11e151d0e0df978a86c30b9c1b040af836202ba39ec2eb124d06460df81912eb10afe0b6804f2aa10ae63c287ed2fb50a8e469964283a7472484a41d183a2074c15c41ed807e03c401484cf021a205c40f883510b200fc8f980ad054622ec15f83e903d90a8e43388590e7a1d0c15181ed0571324e91b85d0992306c41044893897e224a646c2c706960e32644c78b0e6252fc3e28e2f2751321e02b80d6990b06cc0b3943d000a5e9222bc731297e059c2d7859909aa4d5c50e878b0ffa115a057ca0b015d249e2049599124d10d61b48435229d206e8aa93b70d3e57ca3ead7b3160d119e3c187410fa9067e88c811102c2067c233881a8fab04440b0961f0fa9320e2ce84b9023759b48308069227e046a594c32f1ac22ca2464c593002a5222102c8c9040932061978af2981312449318392980f0b648514bff920248d25f8c585065e28925ebc5852b612f4e98797d697a3091c8f14bcfa1621082059c071270e02cc89f43e789424dcc8d1803907cd2f261f2848d0a66042ca4e94b6973b2e745d54bad820245ca3aaccd5187117863aa85e105a20b3c18395dc95371b8480590130dae4052370ca9b0dc21b6c80c4a9b953640325d5d0770dbe1b948414b9d8dba1b9c83d4b7d84a238fc26f8e7296e709a412e8ed109be3eda3d7c7af1e0d093e77b8f19049e3c1a5b6c27520392d9e12e8fb496c7392c72682631c8d2d7691186051e812d4e8608d70969f0c3490441eb9dca52840f54b1b84ce0e9a225c74b0232112cbdc8f46962b14d4a454afb8aca59da578c53519ca51b4085812f1196015c86b8af101ad27e639584088d4702fc87d44e18b122124428863b123e4b5c27084f90a624b345bb43b5876a468c002440d885a27e21dfc3bf15f6103458a41f78c8a07da323cb1b156501fe32382430d4601fa2a7c54f0c0107f6ba881fc96975ecc8eb481781e603c440b4b4987a6454a5a3cc77183646ac5cb4b298b4e4bc4a79407380e65702037c06f1ec527b62a589ed0ede1dc46d093529647035cb3a80bf00092c7e2c1971a963741e456243d382020f4c8ea90b8961303ec92c421b9612086c6f282291de508161028b1b2dd633c21f9c3ef07e6131a102cb1b1bf608147024b1b9c2e5bac7bb4473ab3611ca10dcb09043a086c6f44b0b8a6a042c939946c960f14d4085927728d903d600280bf01e929ae5358b7295eb10d499f4ae784da3fba572cb87170a22545cc49d58026275256ccc75260a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f9a1bcc17d13d509861a1801f2ec227aa0bec17d06f2098400f89f1048a25ec09b93bf092e124424c85811276273c4e989c92d1e275a1bcc17d04c20b4e4f882d305730ae44da42d382a6257c00f832d1de90ae6090874b06ea5a820bec1ff137505de2cf87ed09de0ae40be817684c31fb41e141ff86720eda0ebc75303ae076c1bc812105a5007e4ee81ff002a17ac0ec81d5001a177449d85df2f12007a0ffc59325c6130449d401f8d261c5200dcec307860e6419d81d903ae006c389828a803700142f5801f1d860f0c1cf800d003617742f7839903fe07640ea81db161a3d6c13082b113690f0e0ea81d90f750ede3c596ce85fb0f64609424585fa09145ca42fd958204c463681c70a4231cc1e18c3b15820bf45a0813118da164c9e78c750ef6150c2e384d7067e00545dd84ab18aa317c2c58425076e2ca461543b7876e0da456c890885fb00140988c6d0b264f3c2a184d706fe064c00a85a913ca0bf42d98c2b06fa0cbc88f874b16ca358cb9b913e8b6704c44648c6c8a4304c489e8c6c89af04c463684d70a4244f4639452189ae14841a5813118da00547918593065e52246154521826231b44828c7489af04c463681c715810f0e098913318d90ede0988c6d038e2eecbc48c55286231ca122c131001e31b210cc881238e21f48ad90d724be4c2491641f9837e0ed20bbc5ad0f0a167c26a8731296a5e1487b84ea826307e461d8219168214d40988c7502ee2e540b38ac1135251340d88c19067e3bd4a32832b041231ca098c131172a1fe4560413183f230ec10c8b4113ca04c40858c2b226a0d0c86b9761119631cc84a921118ce0ddc277853d076d08660fc8c3b13ca054c5ca8131185605dc63a824518e611245f8821918323e7c560830f837e135a10cc153172a30ac1a1898306ee2fac5158219158206fc88f8a5f1dd909160fc8c3b02a62e540bb8c75026230ac24f921118ce0ddc31b41f983f22b0412294c5172909161228c730b0a2b045a0813128da30ac4668781066244dc3d181c524d619cc62a859d04420c1686092dc848b2b04a628b9502ee4f4c63a41f9800a054c5ca817718ea27949e24177826230ac0bb8005026230ac3c1835102c227940fc8c3b061e4efc09b883f0b0616042d9848518aa319c1228b4102164acc569891d189252fc27787d1091a00e407e869f1582520462f4245800a27949c58ac083f304c4615893303f204c461586272d9507e60988c2b02ef53ac6394131958204c461d817716820cd496a8c550b0651b4465835b2b522b620bbc13118762b0419a8cde826304c40bb8b4082630be44f389e313ca091463385810a42425460c88cd11ae1d2c89b888702621e64199917517d60da417591df2b3207e4153804f18aa1a04ad6886d0e3e497463a4131848a319c4f189e705f2148460c8ac118e604c419c8c75057e0d2c62a83c30e3e17342e8937905ba0c1462445cd81de588a1e1d0951196435c1a5925f02ba456cad1873b276e4554466863b13ce278c477854d25ae03cc62483c310361f5c62f42458b9a0d1c12282d9192631ca2e6c0050a6a1734b2188d7110e2b0460c874b0a7a16644f2833306d245d45f582eb24ca07cc12380b10511173660c859918e604c419c94bf09de31d415f803901de0d2c64485d105ba2faa290c2d9068e14d408585a1212a007448083910ba24f5c465815f21ae10ae0f696a282ef00140b68ac113ca06fcab48c670a5a16040bb8c73076a0ce42cf92b518ea240c9f890a1183105de00289e502da2b04ab48c67037e091460c811905da447c85091fb01de03ec8fb8c4902ee4de462a43059c5e2faa122c16d15820d1c4f2833327122d040df956918ce459c26b8f9e83f331cc0c981f9067e0d2c8cd8f1d18ea005463685352c862b0446b842b110e45d45f541f983f205b41228f1f06e20da463a8c19235620d4636424583f2064c1bf82dd05b22fac60c83691e3a3f3400a881108562b020fccc2b02c20d0c8c3884910ea07e4639832f0f020c14122976118da005440b41f998560d0c89e8c6d0bb60b7416c8beb183207cc2e681f91e1a0ddc63a8303865a432a0fcc00505b230643a582dd17d6167c8c390d71196212443a834302c227941c394ff212a5684181830518ce315414e824509de1cc4082853d234a27440fc82cf0ee61e9485c85210d121e2485f8a1a8bb744f46368c2b230e435c4658343236603bc27796c6885700143a38b9513ca10ac3fa87ed18da31cc2c284d71682042ca3688cb21ae44d461583712b9a1b14199938918320bac39e81f323be1d748be853fa83608f226bc0052edd10ae5ca842b016a31b461581610686135c6398bf122963cdc16a8b4106ee020460c96d9130e319a26bc00513ca1e142cf921126c24d0c13f82870f7a356c49b4477800a076440c4467a93e097a225c16b2a890ee619d880105e65d920a3c1bf028e0bcc9de4147aef206fc4ee8c3902a62e4c1da8c710696051c95a911f26ce30a460b838917d1092e002854b022e053c8b48188828f0014bbc89dd037e127c2cf854b01f60ee40a3811925560bb4850874b23f6015c359890323ee112c4c689fd0d0a1e2435a824a8897311c5f482ed01de127c632859f18da112c31987b707cf50649ce8c52828f00141dc97791872054c4ee81bf076a0df407f80fb18e2) (ReplayFast.packedGroup 6 0x72c0d440958396152c08b4021800a00840e5801101ea006c07f8b088043072c04a802d28c60054103811300420b2c1218329023500860e580f5003603fc07d86a30042366c1104095800a03d400d913f0202072c218809528c6320a04ac0f5030a00540808207022609c447497af08c243b44b281a7012a2fa45ee8be7048a2f9429683d881eb072c0c380050396053c0348a59003647e408980f4840f0cd4689415783960e941d683b728ba4234432825f02ae128a0d4ce5b04be219423b84a282270bcc10181cb10ca044a0abc09d1acd04e68098ff104ea3a22089c1391cb60f4c1dc86992446072c09c83a504060d742a58117040208548ce8b5d0c0a245432d85eb0cca055c146892b022505ee13b82068273001409c83990036080c6c883d30352072c19d92d5271616740bd896521b209f423080d7082a0f0a09cc0050036080c6c883d30352072c19d827109ae085496a938b0b3a259486c827908c25ebc06b806900ea47e41ef813909823004b9744d787a60cec138801b040636440d4800503964b549c5859d12ca436423097af14b603fc12543d38396248c1e944c18baa175c12680110401101614f84668227044c35143d39016072c10182f313da152cbda8404878709dc10a43b7873250ac72d86650e0636e46b342ef87f2196a169c60d0d9909c60bd83a105a646743328399126e245413842d385a60bbc0bd83a1126d0e766c48214869f152c3b942ef85de05ec1d0802d0b3a0cd486086112bbe0b2c52786950312198c0b3845b090a19cc12291230fee0d3c6169715172d0d3e1908911231e2c546f98b3c86430cac43692a3185d0bbe01683212182577c52782ee864305ec169839914061fdc188c335002a30a46388351069e2e4c1af8c1685df05ec3fb8335005a16741d080152bbe0b2c0c4815b02ce09146378b93167e30a46328c710b12042cb388351157e24245bc8d5a85a705ec973802d0cca4ba43fb86650b3a0cd4ae887970a1e1dcc28c851f062105ee973802d02f6231c62d853d0cca49443dd428b9b0235641328db282f705ec14587ba82f700b49fb86110d2a198433182d31b3e16742be817b0f5e3c62169c1ef1b62094c6ab428b8cca46743b7427196260a2a121c0812cf61c04121420b800a488c34a85eb0cbe3e920d5c1ab1f16399c13a8f988357082c13881aa836f027caa841ab84de3b020a8c15105a5069e251827905dd038e13c80d681a300141d0833b073a0e5c00d87e51aca199c3c684e7142a360a016c33b048a52340d495bd002a0cac016871f21fe50a4a13820305e2009401980d1034e0e84760903504a63f640719085048209ecb4441a7829e3b3c5398b3f16862ce406b879f017e029c48489111676229c8c792b709ee525a068c33b291a29a2016d5bd03520cec122948d005a0e8478a95bd0352091401683a1073e03440d381b71b42035c0d580de836f0e8419d95f0835706a4860801521d202fc96384c281a30914ade81a9005a0e84bc682452b7a06a401680d107420ceca468e50834f0cec00a8abf066a069c0db40d1848a1b9c31795bd035200b41d0833b291a005419583211e7a0a040688abf15862ae453587f715890346762801501ae366c4d780851dfa130c23280d0805b0ceca4690c1203a41cc7608295005a094c7ec8f4b073a40d43b780e38c16368458992c121e638e47d68ee127f60104094902500be038c41241a9ab7a099a0d3c00500360cac5618ab9156652644fb8ab70a5a2af42cc810107a60622092c33502ce06a40d581a7030a04920dbc01506562b0c55f8ab9156606dc53940f5867603d419a8015270e3994194cbe117d22f8ca4c8bdc86030c0465d867b19790b4e5ea867d17950b2eaef977528b9098616592fb04c212445814261a5f62c020edc0152301075e002801b28a1069e86c827d2cd2069a0b8c005216205c4811401f800a52fc398853d0036149c090921d01d6181c3b682f713a21914855931a8037006c00f89c0828305b40a04131aaea2af200fc01f03b626ec0eb89f104c225ec0b093bf213e16044f589d70262127c4af41318262076c4dd81d713e20d1400f826112f60b1c0b0909f13d60edc16a93bf0b02275c5d887390ffa4a1a130c1db13760b4c0ebc1db13760ca4130897b03ae054c4da895f06820b641dbc32d071909860ed89bb0262007c0ea85e5076e27ac1308bf112be0b543f993c926d610144cf43b7a48604c2194c1db13760edc4bd834306510ede0ed89bb0262007c0eb8153136a257c900921f13d50ca6002801f110a463c84a89d710fa435c0ed89bb026205849599135234223e44af8109136a160c2c29575294e1d4c4e789eb07961cb20edc16d03b605044f841db803e07fc4f581db12f607640ea834b06523b0a1bcc1d903aa1c52194c74d0b0a0cac43689631459076e0ff89eb003e07640ed832902a627c44af877b0a6a590c465915b22ae0f0a098c13106660de2098c245026226ec1bc801f098225ec1db89f1069605f2260c1311376007c0ec81db0652054c4f8895f1dea0f0e4da9267127505f62c2817c876f05b42c281d903b628d419f817d92160a5c27d939a828307640ed8140826305f409889ea85730484be641318262007c0a9895f24020ae2098c17d003e25ec130837908922fc416a813112be0a6449d899f0102)) (q (ReplayFast.packedGroup 6 0x545c980b3164214d41ad87f7170e2c4412283d9150e2e3c47491a30c1e082a059c01b029e12740599575294e184c3a3873109e71cac90d833c81672a1c0a781bf016512760a78b89170a00545c98b990e820d2424e8b910a5a160479684f315c912765c2814f17120d2400a8b93065655d438f912d093e2e5a0a7cb8506762e5c0a78b99093a00545c9858506560cd4aba8b87285a1c7c3a69472893b00545c9833b172e16145c8852d07af0cd4572414f80361732059cb89002a2e4c5c8852d0b02053c122829701662e6422c85db172e0cf48e78b8f0922127434f83d68bb72e2400a8b93172214b42c0814f048a02cc5cc801b076902ce14b8b85002a2e4c00d832b0e820d243888b9706722e1c91f9469123e124424c8887171e2e2c1c582d50165053e00a8b93172216042968b89170a0cac2ed871f029e2e643a0834922822e5c19c87b30f722e1c1be9469090a36947bc414f9722176c22c84b92cf643fc48b83390f661ee48f590d9029d245e930833c8bb72e2400d891706722e5c3888b990e8e152c3f99317060e176a388c7111709245e00a8b930b0214b45c48b85170e0cf4356891717321d041c4946916fe1214b3d4917ad1a1162388c0151726161419595672282247438f918f2aea13de84a8b9088b31c445c68917002a2e4c1228497171219f414b84f726c205dc34f8b9108b21bb227bc74717122e5c19e84f7120e2e3a27bc0151726125c14b95cd0d3e005cb1f84f72d5a23d248bd18319b11c46588802c895f00545c98021130a2e6459085350b0a0cac19a81c5170e260c5c2923f0e8250b448b8bd7226e121443692a30ce6091440584af0e21260e19a8b87038a00545c9879900422c8429a82e70d86260a4c2c015172600845908535066a2e1c588935d048a0f645c74983848a00b413883d911d22e3a4bdcc3d17122cd47a88c1e92eb0ce419a832b166a30f461f8b890b0a013ca368c33119a1a04531496f958a13f455a496b8f160ce419249518c2a1d7c3ae8241006643ca40ac611102905ce0b9836f28a51eb622e845b0c2210bc34a45fb8de23d9c2de45e38a1a13644a8459795362e743718baa886f02ec2f143dd8caa1c2a185c60b0e15085e7f58e9f04a63f1a0d1c5fb07fe085a051c01b000a059c2cc8a0b2f9e06c48588e6f0b5e06240b884770a2a068c4b584bf086e255c051830b190a09fc19e957f0f5a27841ee9490886f006c23b85990aee028421b84bf0b2e25a45a9896492d7006c00281b10b32059c0c481710346178a4b4d6850d35258e00a889b18711ac65a38b428cef0cd408995d10f75135e26b859d02324284176911f23f601a48308272895f3694257424b866a167470540958a96167c0df824b022e02522c6c17f04410fae84a8c5082ab462417681191e8e152c3dc83eb02fe05546d0884487d73d1c3dc874b05da04647a3911f1c6250a451582cf04ee25920b2c7ff223a163400a84ef0e6252fc0ed87bf00721e2422984eb2751058e00a8731297e37f45084067884a14c4267858b065e1dec2d2956722822bbc48b87230e420fa41f5863b226e019c654816302ca19dc95880f30d6121a62c4832f0f060d140b0918715e6212443a913715d5199e2cc83770a7a544486f86130cce1cac43342bd90d20d2415e495f86d257224acc01512a704040c349518842253637d8772928f2ecc1968ba6927f09ac75d4913a1fe244a49dce4b04d63942499c933125724ac13482511ba924ce49d826904ba24ca49dce4104a239b40948e3e926b574463f49339f6204a4768492b9bae097470349238b3e1f12489c33b293e244c14f825e9227527c50e4635922618d4134826b1d6a3afc26f8e448fc3353c4918ff70fc2094c76984df1f9118d631a8275128d248e5b98b7d128d244e7fb87e104da3b6482184df20ad24163988c569207306c3408c10815f19240ab4005800a02ba0c8c00503211cf6002873c886b001421a48f3800a2f42463c005179d22760028b4880ff001403f40b3800a02ca0fec00503f9219e0028af48eaf00143ab41bb800a06ea432c00516a90896002822488f7001423d481f800a493240cc005293520360028fa48fa7001472e47bd800a49623d7c00523211e96002889c8f2f001474b4769800a31e2343c0050d0d1cb6002898c8e27001477d46fb800a4712373c0050fa51b2e0028a428d6b00144a8466f800a27fa333c005139518fe00292468c6f00148e94627800a3eba310c005220917de00293cc8be7001493a45f1800a48ca2f7c005252917ae002917c8bd3001496745e5800a5d622efc0052eb5177600296ba8bb7001491245cd800a4f122d9c0052e15148600286fa8a3f00149834103800a040a02cc00500b1146600295a48a1f001493f44e7800a47e226bc005271513060029474894700145034477800a408a225c0052179108600287a482eb00140ba43df800a10821e9c00523b50f0e002915e877300149b143b7800a4d0a194c00524a90bce002922684e7001489f425b800a446a121c00511e5085600291ee840f00148d841cb800a438a0d4c0052171069e00290c482af00142f94023800a008a0a7c9352e02096c139411380360714aef949f24de0bc413840f58c762d2a04ac005089644fa010c3b905e600140e580f501f603fc00d8021012a42e4aa881570d32) (q (ReplayFast.packedGroup 6 0x1b945958b37048a0f4470c86590d6a1c2a059c53d003e5c84466913701661374002832b1dea5bf438f8125136e26cc3928c0a8167007c29a800502ce0cac617843d24021c7c60e830921bd007e002815303260dfc0598c77008a007c56240b382a602cc5a1819302a60114002837f14e6007e277810502fe14f46c5859f003605c400f87b70b1902ce0c98045000a0cac77a85350166160c2dc88d7110e047c0a982f3185a13dc47e980506d50bce00d84ef02fe03f408282f2823f054c0c9801b0a4e048427b8c0b068a0114b608627048902ce1958ef5000a054c0b385af06fe006c1af859901661454090811f09ee30442ef803d0862007c3d4895686bf064c02240b38a7a02ca189c167036205c494040b38b32059c00d80b3036205c49408905235102ce1958ef502ce02cc62b8c1109de0c260bf9328816700f400d80b302fe03f4179c8d5215d02ce2778ac2800b054c19c800518ee13dc9338ac2800b00140a981670b5e064c00d82f3168a3164022859d09aa14f4059803d0ef215f421885e9213a06c456242f383261dec022853d0166465415cc15314e502ce2c2801b065614d4b908509119a1c7c89b90df0f4605fc07e81052f3a0c4c47940058b060ce40a98193008a00145a18c770a6a13dc05985b8800b10ec19c837f0036005415c8ac503620014051830910221a640de42b98d02054c1958ca9121224448ad918f2ace5c84598926714e50a862f5875d0a7d081e14b8244829f02341a583430d5a30bc9818c2c824b16640b3932902fe14f48d4403d820a00f2022c08d029e054c0228125166a53145394125824a531409281b1008a054c22c8c37183e160415097cf1cde30cc61a95bf0912109446588cd114e44dc1038c3f0e6a0ae4aea80a71f7611d42a38c308573307c00d832b0a2a03ac8f482f30e3e51cc61e4207a2b648fc10342a18b02133c60f81b1048a1fe461f81a5186610fc61a97dd2ab611ac5d28207a65630320d2c783292e232c8ad8a67247e30d415c8c0c824b01142ed8045156a054c22c81a500360cec0d982a1185e0d9c3fb874713220494a2391b5037a2074a5d820685430d8c0d9833b06560494849979d01d65bcc78d87f718ed069602281a5184e30dc19d835f22460a8460a41a5808a054c22c854d034a176e1af8ab48a9b1604022815308b20cac1508c1f067606cc84a8c2d119a519489b833f10da0494bce42a182a6116444a41a582ce0cac6068c0b067606cc60d96f3087a157cbce871f048a049413e880b072a48740d2404586560a842a680450bb63bd455845db808a153415085db15620cac16c916706822aca2edc54d054230546138c6b24024b2c63440458a9a0a8402285db0ff231aa2edc32b0bb60b64bb591668bb71fe460e404582a611641958ef5181630543c18345212a459c46588cf05ba456c44b8bdb0f9e141405d8c150362054c06d80d7090a015c02280850b3a303c9418c108a9b0a840a98459167a153453941d7a6c21fb43a3801b2f9a1b2428a80eb04b627440eb454d82a62cc4599858102a622543fc8b44854346140a98a73230a0a8455e85810a9a0cacc028a9d05ba0a6447e82452fa22b122a6c32b1b5212be16e980515391166296853516790a868c28ab2829f02340a7845905420cd48ca8ab485430cac0a982a1095e153477a919514e515368ca8ab089ef0cac5a18ef5183512be0a9832b168a307416c9167067e513456242a182a60dcc3a393170fe6091414b944d06562ac41508a72893b14542a39285156d11661958c15066a0ce40a98c3718d22cf416c8ef52e4231ac46b83730e8e4c5c3f988872cba09120a7c08d029e499c55e414f811a053c19a926715690dae5f682dd1685053e046909501671d2c46b8887029e04841b582d1229a0cac059414f86560b5417583930526499c54e40b3a4ce06bc539917503e62a72046c01b002a2e4c059814f08b2127408c833d02da1d2c2a582ed059a12bc38f957517222a1c0df978b022e47ec850911f171601d4077827326f20232257c0b3093a04643a58459029e0cf417682cd02da00545c98a8705da152c08c801b037e040cbc5811723f6428488f8b91171601d4139854d011b2e3426b808d2e1912760a78b9708b22e2400a8b9316425c8446888f711ae221c466913701661d2c2c2832b093a0914b1c8b7f05d60cf433d922110da1e7c19f8b990e3e4e5cbbf869f22422e2a24ec14f172e11645c4801517262c84b9088d7110e233489b858501660cac19e91752c822dfc5cc910d0e3e24e222cc14f172e12bc543414f867602cc00a8b9306562e2419c814f164211645cc957d093a127c3a587fd26f62e445bf852d0b02424224ecb89067211645cc957d029e2c845c3801517260914b608885231e127c27b4459829e2c8419c80b30fda05520a7c0b3029e5bfc5cc414f97120cac0a788d7110e45d45bf8339170e006cabe838d2d820b541ebc6e70489053e00a8b930a6a02cc00d90950b722e442c18b8d15921d2c5c5862709a20912059c01517260cac5c280b3164214d40a78b8905b20f5c5cb83390d5a210c8b380ef09de2e421ebcb85065600545c980b31642053c5c48ef517320b643cc9721067a235c443838d07260cfc14b97830fe609120a7c01517260cec059814f172e1614590853507ad053e22c833b172e) (ReplayFast.packedGroup 6 0x116205ec5351e6e0d3417e8c1a808b047c098808d023a001419e8153166a14d40a78245008a30cc0d28198808b001405e8c31067a2b2402240bd829e0914002808d067a04c408e80bd186605c40ccd2cb187d05c6002808d087e30d40a98b3500361e0c02285530626048460640bd848a054c59a85350b3e059c0b88c35017a5f3428d8525024223ac0eb81a5187d05c62c18245084a556c61f96b126c1053e002808d02a62cd419e859f026206c40b380a31cde5f3c61b8c3518662c7c244814f18624a2c6a1414f867a167c0b384bf0ca61ff400d8a710e1e1ee434586b524e104c6002811f156904760028c1f067630b42c2832b023a30bc08f814f048a202c0988b3328da46ac4668c0b226e0b9c1ae88dd10da19cc58d4131800a04c460f414f800a307c19d8c2d023a161433d83211222463ca368b3302630084559411f803602346428044823b001460f833b185a161400d832b06ca1fdc2e68b1126ba1f945998245184a1de429a867b092216da002c11f029e001408e837f067904769308206800b05c40a7811f000a0234195811d185a31dc646829705262b0c16a824517da046c32a86b12e3e24e208ec005011a066446596430a6613ec295811f023a0cac43e838d05aa4254b908909029e0dfc19e8297052609140fe877b22864bd4a18871f123a44640ce80a705e619543b982d3026229ca169c5270e8622f459b41998b0a047c0a7811d000a02341bf832b21ae06642ae82d30a6a042c95993892e4624042848911014e0e3438f87a305ba0cf414b9431048a0bcc49c8ab105ae240a179cbe3153a0b5e027966485a7435c0cc855d22b6161408f814f023a0014046837f06560cf414b8293048a07f4646914322a21d34bc392cd05aa0b8438f87a30cba1ce439f873b10e217fc169899d13422082169c9390caa0d3c59841fd80362d145f7830f158906662c28171029e0474002808d29d2066494d8c2f02123074a83829317dd05c608f837f05f20cf20aac6bf0be5053e08e811f000a023400d832b029e05842248af312b60e3c8658f9b1686042447c8c771836448c0808666829f047c0aa811d000a02341958671029e2d0a0aac11d000a02341958585145a19c41c7939b10fe221447c8533226e463c2ae87a125f2055438f8b33168a116459b8a21234a1d1c48388b081db03b40114155800a0234b21853309f642542c2811d065628b41c7884f10fe157489b87a10e3e55d46358c45144205f4122411d800a02341a1811f0656055435696a7185a5f44122811d05da0bac59982d317b90476002808d02aa5a9c356833f02e21b3ca42878d2fa2091408f8343185a1d2c195811d03e62f740fe8b3305a75c848b2963883fb1e342b9874b0a9626c408c950d1bee5774934935b223e06fc4ea4171800a0554356808d2d4e5f44122811f068630b42c2874b067e0cac612849125f2233446b9137110e0b4c0b894850ace1de42bb878d0f1e1e843d1811d03fa1c7c339867903e6308c5ee84612c7218241a78b3285a7047c616832b05aa0bac604829917b905c608f8155000a02341a18c2d184a1a7c55996a70d8a1ab4be8824509224be446888f711ae221c46788971196229c3a5833f00360cac0b88b330a6a58e45ee81f323be118c08e85d90e322534717862f184229141f28c230806167427a41718b5a1d2c2a589b1023206fc4d282d123f618a20aac005011a0d2c1a3811f02aa307460d874724c2573448382450d3e01446094155800a02341a5833f023e0dfc00a874b02aa05c45a2903705da046416682d7119a44dc169871f2b6a0d3c87488110dfe259216bc16d212a31acab48ac485a7047c63b8005011a0cac3cf95ad2f3a013c62c4171823e31dc1bf832b2e42233446b9137110e45d45f7950705d605c412282c992721954b8f4171802a0cac369867b102219a20aac74b023e0014046832b24c2573448382450d3e1b1414b815502e22d0c6308535092223ecb0e85bd0dda315c46b804f110e5e741c9827b061a0b220b8c74b00360cac2c2867b00a22ceca3688cd11ae44dc443879f22ea1c7c39e8be482ab498412282970e96573434f8907023e006c2a5903713620bb408c8b4f054e219c2fe814f0b0a01445f28acd188619348cc873305a625920a7c11b1585047e19c8005011a047c19f92112d4d047e0a7811f048a0a5c19c8005011a0cac1c7887d110a0b1c86b918f2566425459e8c2718d64d243f681551829053e08f8245052e0ce4002808d065605dc24f96a7071e221416392b31689047e08f81258b3e006c29e862709de2d4c3a2874902fe18fc110411fa486047c58f80050f320ce40a7808d00360cac0928c2f058e32341c782d505261b9c5ee4125800a1e6419c814f011a0cac0b093bf144a23e416a838f0526049208fc339000a0234195868f023e1ff40b88c2718d6432c09b8293090a48545f341718ffa00143cc8339029e0234195852d0b02459c84a939b05aa232c149812500fa4554559869f2d39049600d86e717dd047e00d8924816747ac2bb8712800b064c0028044803f2b0c53992011561001629e80050e8e16641bf801b06f64b2c1e9817f23521ccc2794005832601140a980b3168a001459983450b32007c2c2816700360cac47e8a2d225a1d3416a871f10da19cc0928b3128ca109c16b8533090a)))) (q (q (ReplayFast.packedGroup 6 0x30e41958af318520ce4637808d18e20d2c3bd91fd071e242c34f887d10fe091486b91372e4650c40538c5327de31742348abf06d212e47fd408d802a00140108c39065600b45c98af318520ce4637816d0e96042c00d85ad2c8258ac122869f0cf61b3c3a886c518ba023443f8881110644dc8e388f70f3e58fc375871f090a122c247862f08121cf46298c4724361ebc5f483cd18ca0b7420d8531232d023600a8005005a2e4c0108c3906562bcc61483392c561b141b6922b0e96006c1c9917505aa2fa48ef81f305421cf2022c005002a008461c832b228e31c2016c005002a2afc0168021002a00140a980bb2baa04844b181b102122cfcbe780a31cde314c6328c5d01b612fc62383bd190e168a016c245002a00140108c390362054c016833918521fe4a26932b18e20cfc60b8963216d00b601081b12eda0cf2010c33b008a00841cf827104ce0114016859d066a00841cf833b04e20e841824045901600860028015066a30a404c81c5017a2e4c0108311069a0d8460b4021802a001419d8c6f008a091433d8335004241ac13882f1011a3ffa05ed4c50133001400a8abe808b0cac0228981000a01141788335004202345888310811b3de414f8170808b008400280150756071455f4021800a00541b18b93067e008459f8335185253cc428836506ba247c83a4021802a00140108abe800b02640028ab501320114002801506560ce461e816d017a30fc3bd8113011a03cc122881114d619ec2df8c33186e013c2ce853d1ada28dc7a54113a32a0112079c099000a011419c8c3d017a30fc2c2816d065603cc61b852d212a233431d913710da19cc3408c33009e4a04b6a966681e702640028045067230f40b680bd187e064c2c2832b0b3255a429e8b5312ea2cd4a3688cd226e21b43398220817b01149308245000a02643a38045067230f433d8585137e270c19595cd120e1a7c61a849125f223ec46588cd0dd2540c4539137052a1e8c3cf85590efe1df42fc956508e20fa431c4099866a0116002811d008a02f404c80f3186e001461f811329d630f2089c351000a006c24f8125166a091429a810b277e339408f8583090a12646198ad31861040625680bf01b502ce00d80b281e7160400280bd013230fc02293bf023903c61398188813302f4022811d000a0cac3a381010fe61fb41228c3d022630dc29689f71866167404c8b350a96001461b852d099e16141959643087a5bcc465871f0ce6435c9d293490846303422f846105da046424283bb0ee64b4c20a939481330014195852d13ee30cc267858502c2042ca36843d2de6232c46785ff0e4219cc33a90d7274a225c0cb84230132117c230848507764b4c07980f1156a11841dd845f090a26fc4e191cf2f5e30d461883e5015618c420141138b0a0584002832b0a7a044c59a8535021651b421e88cb0e3e435c86f819701de05fc0538b07190e2ad2089c585000a006c19595750e3e51cc488918f0b6a30c4b2a9621151a16ea080c747000a02f44df811d008a05840c985a100360054195810102262cd40e781830a6a04c4122814f181a11bc1bb85c90bea181c90887e5186a448c61b8c3d0ef215dca3684cf039a5bcc21e88cd119e227c61986730cea1c8444b8429132e5ebc3e383bb0c2e182461880d50766586c5ef414f82c20d344f493d7187a05dc61b4131ac16491460689e91879044e0028af8820302f408e8045000a006c0898245020248449d7833f186a124455a811f076a2cd208fc5351745040608982450e8e02f4022811d000a006c1958c3d0b0a040459a85352ec251b44fb96f3067e233461986730fca19bc31d859d132e561430383bb01de138c61b4101800a3e3c60681012b0a1f943a38161000a0cacac287e3050e1b3c61a81cd156a30cc06b928100ea01a4b6f4101869a001408089d9186d044e3a380bd008a0474002801b248a4f9c35f8cd9187a0cfc2d9878d2ec22cd438485dd18b60404ac240d18e8e006c9b087ef124a1b2c34f8c351866140c61840bd817a2c4419d811d008a058406881c503822b145618f4d14e5034605e880b008a047436180d10226047c09882f10caa0eac6c78709050654aa098c29f21fe43a47bc83950edd047e08980bd10162112089c11d008a02f436180d110160cec3398113293e047c098814f1ffe05c67c882651d65053e1ca817a8263202c3dd41138ce61b0c19d819306560bc408990c10596577ca8a86b108b25bca08fc32b17de2fb45fc90c70b0a26b2089c80b05e2195411e83ab04ee093a068c34d06a2307205ec0bd005a091419d811d0656044c3fb80d104e2082c1788981114a2b0c14a855f17cd03463fb859d04ce034408f4113867601140c980bd026209c4089802d0b3a099c08f839711ba191a098c2e70c8d047e13381bd21824364230411386760e7c13883a1005a167408940bd805a167419d81c5017a0e7c1388113860a099a05ec33b023e00b40e28021003602f497381130cee0a2c3dd80110012006404f84310cda139c4ab8106817b04c408f802d038a008412288e90676011408e83ab108a0bc4173829f017a3de45a28353166104c619d802d038a16741ca839904e20c14422411f805a0714010833b023a01143fb8f5306ca16b42ce82450fca15ec8e780bd16862cc459d867b069a0f64835852b146e) (ReplayFast.packedGroup 6 0x565c61442e586660cb4616401f8126007a16dc2d922c50b5e0b395b2848719e432e867f11e21aba0b1c74d05b505562cf87850fda0edc3e0401fa486058c0aa97d124c2490c00d87470fe645e43c6824305ae2acc00f8bf105aa38aa16bc01b24861ab43f9874722f21e34121878f000a0ccc81e87df288a1d5c34d86111f0d055692181630fe6490c00d80050d7e336493097d10b66159c3c68b872e922e147979201164205549e485dd02922dfc4de8e9885a7167c2514163972e0b4c630801b158647d42bb87f30d7a12b49ec87070a46058a169c2d318ae1afc00d8cd90fe61e343ab8ac285a7160c2448ac302362d0c66c926125321de4616850111950b3e3fa935e859b160cb9442cb80ca0912164c533213505fe00d85e281e705fc07940218ffa0082162c53d09e10a9e1a083888543084430d41df83be50aa0d1c02b0345048e091895e8517070c17242878362231a141c17f1b1d09c62cc8bac834f0da4b4981a706461e54153815684cf06fc03a8069049f06a40c64219aba22dea0dcc1bf28c5066e199890a82c711ec40c40bd87064042048c63f06521f0a032c09100ca20242c9888923ca066c0dc80bd15322bfc0858537192e5f545878ad507ca08642ab85550c0102f640485931112479455b880900ca02440dc8593111247940cd84b5192e150c05e8163157a2a1c267853702162ac4b2382198b4a1d0428593c08373164c44491e503363e342d284b5150229ec5378c970a8602f40b18a7f14ea2af41f28741022221349e04091901247947c68a73101202448f2819b150d024640491e5153a0d2c40485931112479400a82dd0122497c0ad829307224f7c10c409185ba042c42591c724962ada032c80923ca066c543880923ca3e34539834b0122164c40491e511122adc2a18c970216093cbe9874b1576019416a95f680cb164c97185431112479425a80150ee25ed43ba871f0c5e269c0328abd0372396a127cabb0a6e0f941278ab08123164c40491e511122adc2a18c9703363e3425a8a9114fa2c041a5853707ca0244565824fa37e155c577409194fa5f4c0488aa505ba0174acb8e2d06d22b7210ac1a721fa055a103c1c312b10036004800d00162f4a0d2c1a51c1d07f601b945d08b907e612f95df2855075e41e818e839b4bf40c741bd84c63e520d2c2631be906761318f92833306645b182691dd506665b18f0b04de3b9a0cbceb904d63a1a0c4c6110615061602088532d31060ea8a940482ff08d4bcd417b866645d20bbc479087105c67938e4f04de3bc20a7c14f0dbe1b94843414fa0fe1b64840412585ea0d3a08ec12101d5023e1fc808e820703fc13997370bdd03c622a91d8818b040c14740c182ce5d3c0d780c5018203c2089c2152b9904260f9828c82070b1414640f3806617f487940bd8ffa5f4a051c1f305d61964af040998b0a0d2c3fd408d803607e2016c747272d00862a38653097e29c4320868b0d0a207a002c015000a2afc01682d5000a00540468b3f0a96008461c801b037e045c04c8fa302321d2c9c89205223e47ec02b8c6501de06141398c470d66028c05e862f0c9218141f38244817b001400a808d167e00b416a81bf0132008461c8fa3240a319408c91fb188e14bc0a38c6f0b12447c077874b06560d3c38f88b709ca31c445997d1121e596c12240a3800a00540468b3f005a0b540df8099017a008461c8fa3240a319408c91fb188e14bc88f80ef0e96051c637832b01460d3c38f87370d9a22dc38b8a2b18e20a0cb0640a3800a00540468b3f037e152c01682d5004230e404c8fa3272201d488f80fb0036028c351811923f6311c077920518ca015c317865b2cca036c2088c52817b028c00a8005004230e40468b3f037e00b404c8fa3223e03ec2a582d5272201d408c91fb240a1d2c0a3801b059e0b4498983071c6257748cc85d90cb61c1443240a3800a00540468b3f037e00b40108c3901323e8c88f82d5240a04640a3854b1186178204cc015000a023459f804580360c3a016c005002a00b45c9802118720cac0228c290686058404c95ff182d02660028015157e02641228005002a023459f82ed0e9604640168b93004230e40228c290686152c00d832b037e4aac08191fb2142447c5f48c65188e015c35980ef053214bc31994190716314c44084d72346225c242923918b902660028015008a30a40468b3f005a2e4c0108c39065648646388343238101160028015011a2cfc02281190e960bb416680211872152c0168b9300360da43a78099069631c443385fd128102660028015011a2cfc022836905da02647f04045802a00140108c39067231bc0168b93182e0d1c051824524c20112051c005002a00b45c98c170222008461c8347067231bc195890a811b028c1228005002a00b45c980211872023460b8347024e258c085832b222630a419c890b18dd028e0028015005a2e4c0108c39011a028c19c8125185231948c3816110922afc92180b318e20df462987830de6354c62e40a3800a00540168b93004230e40468c17068e049c4b18c6f01460116638877b0089028e0108916811b001400a802d1726008461c832b011a0264614911305aa0b745f48005002a008461c801b052e0f5c19e4099802a00140108c39052e0a4c1228be905d60b22046c005002a00b45c9810b0042)) (q (ReplayFast.packedGroup 6 0xafc10a8119090a12fc25685bb119e471c1538b4518b23134631810b05ce2f242818bef014e1a7cb1642a7823212fc0108005057e085424285bb1196233c8e3962304aa011400f8099023212fc0108005057e085424285bb1196233c8e3962304aa4edc05397870d3e1dec46b8887119a44dc151c0212c5a05eca188be284ab0084022801f18ee2d0c6259787276e042c17383690d3e029c9568bec8233008400282bf042a007c12a869f05460464a3688cb2f0e588c63b4119808a007c002801b168a2d0c8aa81188547095434f8021000a0afc10a804502da007c36986c10d76069c19985f50c920264a3688cb119a235c4539787226e221c4f789f318b2318ca18917509124d2c3be877f20920fa4977409986661e6404c4255800a008415f8045003e588c151833304aa02665a2979f013109561998021000a0afc10a801f28da095446688d718b244dc44395ad22ea1c7c49c8bee8547011400f8c7716860956163834b0042001415f8215008a05b4959946d1222232c9db80a72c5a1f3446c86490e1619cc12a833310d909565f6836b144d085600d8b1f0fa6523a0a3d0d7276e5c8c5a2411b814251fc38a40db82da11fc2b2818e8167019c00f80da81272d5c28e83ef042901160228005037e021e0c396a50331008600d8021061e007c0438093012b0ebc63840938126021c00f8b4500ce2e648c390d711960d0c002801b2ec251b463b892d0129021e033957d00ca0084049801f06fe001400d80b3167e2e4c0b0926d257221d489b8c17023624b46378dab065e320438f808704aa1e7a08dc09300ce01945c980212572305c17586550216482c39c800518ca21a463787fd1e864cbc7c395e7065a051c62340b381261e0c033957d0042080c00f86d3016625f44bc8b210a6a046c5c88581212a2b9446588cd119e456c89b88970e960bac3e887cf0d3e141439d873f05465d245cb843d2de61adc39186730cba2e2c1ee92ef09720b245c642a3804219540498067000a1ff47a1932f1f0e579c1968b8b028f0a0c264411b80ce25e44be800500361374392892d172d02ce049878300ce55f40108161277e04dc84f92b9012a1214032801f06fe001400d892d0caa2d0ca478c1b256612ec6d5891d18961cac3e8848d0d3e3184385842d297a1a1a04acb1f0166448a010c09300ce007c002801b0042051c04a8b21168a05841a18783213e45b45a18581023324b459e4095828e024c00f8005003606440df8095023631ac4c38c1d02320bb4850911f23f6099c0778c4d0b3a504a08dc34302c206fc00d800503221e0c84f916d02365aac58f4147812600841518067003e2cfc5c98be918e2051c63782932d3d0a8e00f80652f4e2d1204ac0210126019c00f8b9916fe2c840328b93000a006c1538b8502320bb4850809523f6099c5cb8b8b0b3a52645c640db973201945c940218126019c00d8021065a036c40182a3230e444ca8f90d705aa2fa45f088cb0c6e02cc74d83ea8547007c15140db8126019c00f82f317322dfc032957d01b60b4a179c06705e6007c1a197612a3e0b4c0328bee85e7049c1b5907d172d0b4e5f48b93245e31ba010d0cf0126019c00f802105472e4c5cc8b7f2afa036e16e853505462e5c002801b065a459c4968b908043433c00d918721ae232c01084bb2a3e2fa484a8be68043461c86b88cb0686001400d80212ec25684a368c57125a2c7a010d0cf00362fa416e9597004231ba049c0db1846007c61780651852019c5c396a7012606fc59992b3122253fc169943118590b9e16e924a85a7007c61780651852019c5c396a7012606fc59994ff01b6308c2c1916d02b64acc48e87d10d3e00143fe88d903af167c0eb8f8681b7036c0598c2c81b7167400f8c2f00ca30a40338b87012606fc59980050b0a427cb90815b1196063c9db80ef014e2c1c02b93fe8127007c61780651852019c5c380050126308caa896ab02b6427c6164093812604046124093803e30bc0328c290b06019c5c396a7000a006c24485bb11964edc053818701b6035c04980ef097e00c45998c210bca4de46134093830e03bc5784067803e001400d815302ce06c414382d71cde46540338459163e024c169877b05ce308c6128489147a4ca460542e7803e39bc8ca806701260b4c3bd800500360a1c16b8b1f02a611640d8816705ce0bcc59d8489147a26a459842f3865e0d1458f972d05461d34b798e4d0e720b5422386b707b63c92173c16702a62ce4900932918210b4e033801f1cde4654049800500360a1c16b8b1f02a611640d88167041230b444a93291835024e0a9800500360a1c22c82d70362059c6178c6318d63164adf88cd0c7644dc049954518ed024e002801b050e0b5c58f815308b206c419787812e0e11b4b698e4c80cf06c400f80672f7e31c2033d195000a054c0d88e6f05ae006c143816700ca30a44ed89df167e31946298c5d012631bc0339329182d024e0028c90803f007c002801b01260b4c63796011585024e00f801b01260b5417382f30caa2fa47d182dd24322cfa179c09300360b5417387f30e8e007c71597d111350b9e3f987470b26150c97185210ee9024ebe8801f0126054cb7d8b93182e211c9308c2881271e643f98747003e006c04986bf016a33642d9878f05ce12d42a1870929761a6a173cb3f1726) (q (ReplayFast.packedGroup 6 0x1942ea85d70d161e5a032c7fd00ca01142d88021003e0dfc048806702ce29e40e797d881231ff4010801f06fe00140a9837d173640f41968ab280cf1ff400281d680cb1ff400d80050b3e01142d8802106fe05b48de872923760c9ca29818d02e61ff4aac86850df646f43b4825b0e521bbc0e78d8d04ee0164387862d242e1312022c021008a2afa02cc54b0b3e1ff439697b50bae179c04840458042007c0328ac48043007c033809500ce0114010800500ca2cfc02c86ef18de1dec049809910fa0ccc0bd91b717d2268c60b40998126019c03280590166011459f834b21ae5c8c05393fe8127019c0328005004201643778c6f02da16740c780ef2aa212e40598045167e042c1a580570126033c603812f182e20fc86b97872e461a7cb7b8c5d08d20da4199903880b3019c059804500ca2cfc085834b0042006c62980a901de026463287d318de1dec02c80570126301c0978c17107e21048e390d72f0e44dc44097230d3e029c151409380ae13e429b92cd188e246404291c717d20b74096405980ce019400d809918ca314c054810501fa011459f80930a6e311c25f80588127019c0328c5301520264632810501fa14f42cc84d501de02cc0228b3f004205b400d8c07182e27e405584bf0ca60f440499754815701940338c4700ca019c04c8c6518a602a40778045167e02cc6038c17015e20fc05540af80ca019c62980a901de011459f80b3180e305c00d8021013231943e98c6f0ef60d2c86b97872e461a7c05380ab1082471c89b8881054502ae010810501fa03bc03380b3008a2cfc085801b245a0b9c16a851917d10266033806518a602a407780b3008a2cfc01084dd0a6250946038c170156026445c8823245a0b5416e8be90f361d2c00d8037078502662c384e323ae0eec04c40ab8b0e019c0228065167e14c426e80a901de02cc08589df13b60d2c02b8031025e35ec083883f1082038486b915b2f0e18ecb91925f09c6475c2ae83bb0c060f1462387cf0a8e194c8bf873b0fae3172054c067016601140328b3f02160084002962318de162c054889b05ba2fa408c8c65015602bc02b89390e3e35ea08cc16d0b32063a057c067008a019459f80a9025604a416e8be911360014010962318de02cc1a5801f0156021462383bd12721c7c4aa84e1115e22d4b9197871132029c34f968718ba12b406d40ab80ce01940228b3f01520b745f489a3113502a603380650042588c63780b3008a2cfc085834b2bed02664498c4680cf0114010801f000a046407780ab057e08540548067168a307416c847280cf02a4010800501560afc10a811901de026438f88ef008a019c22c93f11829019e05580a90132001401082bf0e3e0114033801f00361f4c17986b08153008400280ab057e046407780990e3e23bc022801f003602a45a28b39167a0d2c3e98163168502a6010800501560afc10a811901de007c2398b0705ba015c05489a317dd02a6010800501560afc10a946d11960464077847305ba026438f88ef2f0e4edc34f80a7015258b45f340a98042001405582bf042a51b446588cf238e233489b811901321ddc0778b0700ae224c00d87d304aa1c7c05440ab81321c7c08c80ef008a0084033801f00362e645908535059223bc4668b91226e1f4c5cb858501530ccc88640998b6201140108067003e0dfc00d814701521f4c04c8b21172e5c8446588d722b6221cab38b851b560a9a04cc0a92a8614f40108599028e0464077816d000a0afc1a580ab0e9602642e882d5251a07ec8cc4099800a008415f801b0fa6011400f8099168502ae0108005057e02a400d87d3008a019c00f86b10132051c1a58067008a006c01080a90fa6007c358874d0ef6001415f91ab060902a60a3811901de01140108067000a116405480ab057e0d2c10a85b927e2232c5988c11182a456c2e893792b460b546078739251902ae22c8b21170a074c5c840a9808a11640a3811901de008403380050e9602a45908b910b024254466863b226e138c1dd80ab20be1bbcb338b9706665dda055d28d11260b5402b8e7881530084204874b008a11640a3811901de001415f834b042a16e446588cd21ae456cbc393b70c7607b447784e307620eec30180af12ba2ce49bc83c5166e206c938928d11262cec5a1899901561aac35480a90e42038495840af8762029c34f874b00361744583925f2b460b54015815d0e764a3416984ad0d72236c23f8511086602bc8cc42d385a64de44e387d718850b4e4e687d7189d07b60a3804500420d2c08c80ef167a174416e893917cd051e08c80ef008a0084033801f000a2e645a282bf042a316423982d505b20b7460e8bef0caa38bc8cc8c4d0a7a5ad208cc5a1008a008417c801f000a046416982bf042a0bf4be38459060e16e44f789f3168a307463588cb11ae0b641a3801d27ae051c44385d10722057c0f6430785a6019c0228119003e001401096230d620d2c3a6877b057e085422c93f1060b50c460842fd80ce011408c801f000a0084b1186b105a60afc38f82f3866602649c4914318390b4e08c80450042019c00f8b9916422e1429a834928ca588c5cb42c980364254b218b910fa62e5a08cc04500ce04645908535003e2e640109623172e0ccc3bd97210a12235c38f888712720a9e0bd8b7e82330114010801f000a) (ReplayFast.packedGroup 6 0x97a15dcff31fe23b1c2078fec855303ac30a87f50416006c00a82a90c8a2034413825e855343fc0754287802a0a1a153c32f18410a8e7f68e0d1fe20f1c7ce420b8fea150c3a394bb01d6006c00f83b70415058e0b18a1704d209bc6b942878b222902075d39f12421fc400d801f0fea1d1c2a180150b5a0a1c15182370c8a193c17585f7101a0aec210912509b246bc15480eb00260fdc13f94a5054d0aee335865f0e290a9e7b0871485475bec00a87f5003e248414382a32f564e7a151cd6510c2239472d4287803e2484326864300361fd42fb880d04fe150c3f890ad1ec2005412f4267800a3cba130c00502a9095e12b84fd150e007c12282c72441096e2ba80470351095e34e8a7284ab00144ca41efa18207ba111c27704bd086e10d8d511aaa09ac6a6421b843615c46d1421b84d209d46d641ef8ac615d40f78215800a063a0f7c5170a1a00dc0f784db09aa00dc08385750ac6050c0fdc005031907be20e86592215074e0f781d31aa209446a641d384ba094c6d1419980ea1a246a388bf285607b40b58431145e07047c387a71b3a509203ac00503a606640fd94cf074e01d4004945c83f7066409581d30cca07ec10a869682c7058c50b4215900228020fdc12b100a3e1a0ebc39d020106ee26a974b037619b20ccc2f103ae3e1c0eb83a3033107b69e8859f2c46063c2ba974a83af074c332861112261a6a0e9c00503a6007c34c87b11c51074e00281f9000a50ac87093550fc2061c0e28abc8373352c12982691f91067e19896f2820b04145b3417b9a960944739408d9cee02347524173842e041474141639a9a098c6a2415d82ba3dec13782691ed1057673f8e9504c639620a5cfef04de3dc20a3c2631cbd04c67e58a8b1fdd04be1788912825b08bc146412b803e1a6208cc01f0d2d03ae3b58529058603aa082c26904a239c2080c22b057503f6002942a80b7016c40b40fb84e6152c03740e18b3e061cabf94290f89036e242826108260efa068c0d1091e126462e40d1988e124462140b5acd215f2059c1872aa200c40d440af8f4e4402055c59d049d026630895e281231994308869a811b094474440758cca359a02dc05b04d25e3a02dceff04ba392a02cc005033101565f48bdb16fe28cc59540459ff22db4748402188ce50aa00fc01f008a019461c805b0042001400d8055181a01640b6976d24c255445c48c3f186646ac1a98741166a06440dc8c371862172c249937917ae03bcb118c3c80b3007c0228055181a019461c8021000a006c60f8075166a14d402c8b89050e0b5c21b87f9289a2c7c2428c3f067e5da202cc01f008a01d459a8c1f00aa30340328c3913d2016461e4075803e011460f8055181a019461c805b0042001400d8153032204045c48c37186a133c296858100ea30fc04686bf0bba1fcc66c85b30e2e316ca224075869a16843a0923f2b3e067c48e4055803e01140328c3900b60084002801b2fa24c9c61f8b8900aa307c3c1816100ea064408090a1186e30d413384cf0a5a16747af8c3280eb015400f804500b600849938b892fa230fc0328c3900b225ea02ac01f008a016c01093271712019461c800500360afc10a8075166a1f5402b89a317be017461880550ca6224c1ef9355043501d61b490a1223e099c03a806901f6159c28f4065af7e016e0228021003e071c0d881bf18722e2459a805b187e1fcc3a380b50262307a02dc01f008a00840e38c39037e2cd429a81b11712016461e9643119a44dc31d88a30b0a00144bd91ab0ef605b415f8c0d18660da434087950f3a016c61b85990a7a25a45a98e5a80b71c7c3a58045003e001401082bf1866161402d80ef09be019461a84ad017e1b0406d4065891249f202dc5850a6a007c24d84e305aa4a349684059808a007c002801b01a224b43fe8c3f186e16049df863d183d011601081c5000a202c1d682f100b600142028f8680430084543801f156a06cc00283a88043007c55a880b003e2ad48998abf000a0f545888ab1158a46ac4168a72803f00141bf801f004201140328ac500b22b0c048809901562a1c4b7804f066643aa055c02100b22b0c022815314e65c8446b888700ca60140bd8a9c8133161455993bf065e2a1c47e8153095e29ca048c021003e2b14022805915862ae4048837f12de058a048c021003e2b1402c8ac30ef601140a98a732e42233489b943080b30194002801b00b21ff40108005012202ac55c40918042024455d8045003600144968abd212a232c453858100ca1d2c057812102ce16bc539848906ea4a24c028099014e2a74bd182d51f764adc55b849d07c6141c3298529211e372c1118d7e81230244057c021008a007c562837f0b62001400d8a87039e24b455e8581277e531c559405985da0162055c68f0ffa456435287be81530e047fd40998ffa1d2c090816706ea4a24c0282d12f46095a048d23d00c9019e1a4839110fa22148ad918f283a455a032c021008a007c03280670121025629a91c92e41019e29e84d5012a011400f80650042001400d8ac515622b0c03395670b0a14cc29a891d156e29cc8c786532caa22742dd8ab9090a122455d85ab0c420fb40a5913a812b01940228021003e019c04885330a6a16641e887332aea29ea049c0051cb5024655e852d00cf2b1455897fb15850196002801b0ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2c7f98043050a035472d825f1c46083c02f882511c207a413f903b056a222c814405f800a08cc1428e5b0c163a9c06a8e23004e3fcc107835f1d96010c00f94ef00be0fe4472823720520a86094883d1db10a16002823306be0d5c06c4233800a097c0028f2b000a413c1198e231fe60d7c76580d520963a9c72d82a1050a410c30b82e320520e1413f903a846700147f9835f1d960f8442c882b10aa0b7c1088ea71cb6009c04b888d04660fe482190ef014b10ec052435f800a0d7c1b04365841e01043154361800a0d4c0678e231d4e009c12f904b1fe6087c82183fd06c10d8e00288d2843f001410f436184f20a047d39055041e06121afc0d31e550d7606a8f2a86af368472d4353800a3caa1a7c005209e068c860904285af001416b434d841a0ad46ca414b800a052c7c2433d9bde09bc6eb433b800a3e1a19cc005285250ac3328339003e4ba219cc00528521ec47c3414b800a052c13182691cc10cd600d8156865700147944321800a248a162c3a3042500e601c8a5a805743a4002860b04be00ac2f382b3849a00248794117800a134a015c0050cb20b14876863504be376c1188655040636841908245188a309c08b8c650a6600ac61b800504be045c632804510025bd4634402b800a0a5c1968f9d1c1a3f6c159802a8643182c190417d866605f2190d3a321e50b16305853d21a60b12168c00500890b3e574901a850700dc4d542258216066a0edc513272506360e190a9157d053e3a5873c822f045c00ac0151cb61d8c0e3818c822f059400a814f0ec6430408b860b21e620f400482cf049a0cdc0d5c6351579045e00f8245022e06ac0b2948c8357005489980710272053c86090051d1606ac242907083571b848068281050a3b220a7c0151cb5045e00a8e5b02ca045c2c7801f002a43043d684610b862bea08bc015044a053c168814f218244cc2a182830356076c7e8843b003e03ac00d801506421db43b78749045a1b441228071022e04e2190c60b046e1bec3b842258356163c00a824d273a087e8608e5a8357163c00a842f08c243040d541db82ca00540ed83370ec606aa0edc01503b618540d541db8b5203ac0b2858f295e076c00a8e5b28520b3a0edc24d1e4243647194165802a1ffc112821f044a1994970913d003e05943978697089e1eac2c880150b5207b4861817902c615f20b2c2250ffe007c0b280150b52076c15d8321064b44cc0094321a84a07b210fc21f0012395c72d431d94625d2a112c7ff002a38a210fc7ff0449063689980150026164c4988187043e0632189c665062246748cc43118c1a0c32112c0150b220892186c6650d29053e00a81aa808b053c022430984d23af20ddc1bb1bdd0bf6217865085e7307c1988c3c85c708d46bb40b5a1b202d2170cf5521b10b261348ddc855b09ac13a8dd685571c14265425d9fe6413c36e9054842f3ee412e8e86811b02345068e1a80b7001402d4213800a016c002817300ea077e2ce818d291205acae8417382e63cac78a82691ca105ce0b98275127505ce785826d1c99002e400800a820b085c082817280170c24080945d0016577c00282ad05560d5c164945d0066527c0ef82e282030014080942b1cb619943d8880b25d106ee1098f4e820303f40498075000a040418e96690e365774269410181260bcc03a859d000a06ec080845102c62bb20ddc09305e601d42ce800501ce063a080c09305e619940dd80750b3a0bf4002818d07460714170818f02ba0c140838e63006204044868a9c85c3024c179800505c201d42ce818d038a06cc0cc830b957e013c54341bb812601d407e81bb14a50c2600f92e683770bcc33280750b2a1354002845108a6351c2be87a7063a1c6c0dd89b8860f0a5473440d181a2070a182d6bf23390bf604982fd00ea00140e0955085fb03f4179c57b0ade15d42b4831b2e950b860498807101e4b9c03a858f000a072486a818c851714f49f24259929e110c73d902e824b02041698124840f156c2a8854e83bf1bfc9fb40f9804e017a015cfed00563b547fb812901f221bc17041c3803e09120a7c14f1d8209ac0028eac829f09b4134800520b104ee38585970489045eb4490091c2e0f1c7d04103829e407480f86d7202103fe3b08d7c80e30a5c55a406fac2a15f2009cf8d2576070c2a28593002a16a4864801b040e01bc17a875b00e206340c3828b0aea05ac0b480ff02761ef42948de30026086400a81de80e3070c464406fadf6164c0e190c9222e006c1228f8d257612142a280150b5252240c6800f030e0a2c2ba816b00de01c408b81030e961d6453c825905e60bf4798863315390bf66188be118423134607832f11d90bce62582591e6218cc5f6401380260fd46f184c685a71d6c9a9414b82963a1a091c36912d6091c3a582ed024609ccb1140ab815603fc0c3418b800a062a0dcc4c1164505ee0dc817a85a35a94167c59327a90b269e8832485870dc4ae742bb8f1659a2154d3d110c5076653c818e822707641248112850f0dc40b6879502250896aac8934835b2874a149622823b06b4254811c8417383415d8e8081d7164c10580151cb61fd42a185c504160a1c1e080eb0036007c3a380150c2a0aa43ba82c3059e20342bb857b0f1a1e3c39b89bd045a08941f9846109d2469a161c0eb0fea185410580151062) (ReplayFast.packedGroup 6 0x2d4a04fc00502da43040c782a90b32506c0d54061800a01d4aef91a6801700140c180610312027c20282f1042606cc03880a5015a002c09781050fee02aa056c189001a02b40e1412f800a01d4aef84d32ba1027e002809f1f0d01860028199025e20040304199800a0664049412f800a060c097821303822cfc2cf88011cae002401b80051cae24d40198932831330a41988c6e830706240c1819f800a38a20c1c0050312060c2cf89350012395c7c341899002060e0d18189013e084c0e281c1038619ec0c1800d06622aca0c1c005038619ec00f90c100ea4fdcaef92e7149e060c22c87e1033e309a04fc005036e084c0e281c1058a03f404995d10cca01d40b18d470012027c269859d003e0ce4a1297e709d623120dbc0050426070420280fd0126574403a84d3003e5094452830c831300140d18189066201820c4c1a3031207145594189838619ec7a58075032e06220d1c213038a2b0a0cbc005036e57420c4c0052f2607aa0c2c00503e24fdc330866312ce074c2be4155855a38520a6c005001a19f407b86e305450526002814915ce3a8a0a4c275032d033680682691d71018e066883b00c504fe09f80f8828b001410d413f84ea09a47fe40f9800a3a7c741826b1d6103de0028ea504da04e2056c67b18dd02ae8ef8b9e814b0e6c109408997e62e045968bfd0eaa047a039c0051e4d01c600280608097001400d8154808300140554029800a1d843b387be804f0014b7291a6804b001407b400d800a0004006880920b100360028027000244cc12280711fe50006002825f000a000482a800d05023b2c82c8213073640ec7f9837f058a40a413d8fa7041a0ad415b94d8801b00147958027156a00147f9800120aa0a5c00686bf048900360028ff3052e009482c8027001a58941228a95035e29cc3fe8b19162e60143bd920c801b001482c800d003e2042006c0051fe60a5c149802506f241640009055004e00a453982450dfa1be4360904b035e2a14549859f091a12245478a910a924394039800d04e6072a014c0051fe6009c014801f20d100a60028027024e073c7f982971dea007c84b973a804b00140009055004a40ec13f825e804b00140138193039e3fcc82c800120aa01040148025156a0e141a590290d7e1bdc0a4814d155e589c56b4041804e0d1c55a4029ae762ad414b834b2d922c72012c0050002415401386f91fe6413c1148211043a00947118fa701123e22012c0050452089c0528e228003001401280011fe5009600280250052412c0f480930d3e009c385870d1b4208c471181e31d4e5afc4b9904280030014014904b0dbe00940f48093004e2aac117822d046207cc71190290002413a012c0050052412c0f480931f4e3fcc36f80250082388c02580ad20760e148148237069d02b605680f88253001412f40f9800a3e9c014904b03d23b2c4bf80971d4d01060028fa7004a3fcc014904b0dbe024c0198da1046a413c8148041207602b41198eca815b001413e825e80830e141a64025800a024c0f190430052412c7f986df03d21a7c0138aab0e1606246d091071c4600941fe8184805300147f98029205207a4056802700822a8c1c2903b04be03e413b8fa681f300140f480270082416407c8aab0e0a413c1078e230126068c0f1904281f300147f981e9015a009c0208297154501060568027156a00147f98297000a3fcc0149029070a40ec242835314a24164056820f1c4607a4049802702521c141188fa72d32010442c882b1d4e03e409382d90d42073a094c0051fe600a481483852076083c1208005044500a6002820f1c46024c34f8029046e08b412e834f1f4d00a61a98485149600140f48027015a2a8c16a8353041e388c7f9848501261a7c82c8aa90052073c539819302ce14d42de88cd11ae44dc443838d067e04a41579289027e3e9cb4c885710f2051455083550f9643fcb838a1d15590516b798345155a3f0c557413f800a0b0413c868305f62a82094caa3153e0d241a0875b155e46b45504029800a07a401380ad15460b541a9820f1c463fcc6de8dbf024e04fc0a2814d035e3b645428029191a0d945578fa70e8e0bb492040ad800a3cac0028129015a0dfc1078e231fe607a40258fa704f2097a094c00520b20b148148285041e388c049869f004e097430582a114e502b60028ff3039241641cd82c520520a141bf820f1c4607a4049869f004e3b2c53981291db200dca1490571d4e02b414d825d0c16441c1188290815b001404b820f1c463fcc01f905903d2009c42f885d105e20a441981e7111a02b482783f908ca0aaa142c1c10425083e002825f000a024c0198ff31b42413c30c820f046a08bc8148fa704663b2c142905703ce238c47094e121b50a1694780928467001404983e110b621ec0f3942720ad083ebcd809283d3001404981e91c46080cbcd41e9800a3fcc1018093045243a482740a5829240a202fc6df0385010e36d81c2804f001472d80051fe607a47d38027041e08447118da1209d009e002835f1d96010c7f9805f20aa537442a885905be20ac41b81c30dbe412c1ae80051c46412c1af8ecb003e3a9c06b8097004e223452580ad07f2119405284c283d3070c002805f16260972000cc19080200042e782d91071017e002805f1f4e09ec12f405f800a3cac002823306be)) (q (ReplayFast.packedGroup 6 0x1cec1218ca88417150c0fb801303ae2a3c0638adb125e2bda0ebc03d018e075c1228c4317161a9cb26815b82b620d2009c0010026031c1658b4d16be0cbc94b8c43095629ea0fbc0010a86004c01e8bbf2c9629cc0638b8b188600f416a815b2c9a1a9c57e41f5801e073662580c7054e000400f87c91022099c01ec0c7007a045614b81c2818700040e3801314e500f601e81c7156d00f600080c7022a0d2c0c981cd007a030c0e18c47039e04f402781f5017e07dc34f944311960b3462041f7818e2cdc16e962d17c107d601e8115188e013c06381c3069607341b486d305d2130c7fd4115822a2e2a0e6c03d0186073459b40c38002031c00980c2839b031c01e816d181e483c76f81cd17161de414e8398807b00f408ac1b1156d00f6063803d1716045424f8c212d3e312a08ac03d171606fc55e80010026311c064d4e7184100f600f8001018e00f40e38c4701922f144a38b25174e25c408a8535068a310c34f939b2df2160c5e040c9818e0c0c610403d8002031c0e7803d19662e9c5a6834b0216066c0b28cb4807b031c1818001018e0cb41a281cf0a86164c2d4898b178a41b44b8887f188644dc0b28bc71f0249ac33d8589178200345e1803d019206a451b41d789565cc20a1d33b06a2249a063c0011861030e62380c30286425446590d722b642640638c0f0002030c3e4801f10220a920a1c16d05523112061c1ff0246030c0eb827102862af20ebc01f01860914623849f1786322c0e48207092e3142061cc470b3e07fc00f8245212a232c0fa974f0186075a0fac1f503fe048a0facc0f212a232c9828b8a83af029c7828c42818f559c8a28bc681875d3c06382a1018609ca0e6c34905b2043415e41c9857e311a05ec0bd20cd0716340800c80cf0b640334111822214d416c8db6813f1bfc380809e8383068c0c183fd044506ce1ff8234813f08bc04f83fd015505be13d8240816b004405a4149800230e20a1c59f10ee006c1dc413d86960b1c1c8412f80020bda030c26d04ea024c25f90ef00c21c140b9810181aa034c10540cd8292033400640f98ffa0cda052c0ed0c2a02940f040ed867603f404987b106210296a1490c1149e50a486080a5284e0024076859b01f2588c1c240f9a852430405280ed0b36509c019861500361ec417e872902ae1d7c0fb40ed8002509c004861527ee1cdc19b82d10e8a09344a8881104f65732052c19f02521ec49738a4f18b5004600d8011001250940e5407f8af2085203dd02d2066111c4a7407581de061a000c001038a084a029d6850619002e068814a8003000410982c50392002a000c001067501162eb8052801706cc03a80f9014a002c1ad800106620d6410980450202202c097800504be070418692e70cca091c32788a50a1e08f40fa827904f6058c15189b900fe01ec0a1813d02ea03b203fc4850cca05b454b8779039a01fc9c7816f073e2afc0e1804f1be62e145c78a55173106ce000809281f303e400540a58016029407cc80127c5029600580f902da0e941ad800107460294080812f04be06cc2b9856d02ba024c03a92232fce0a6c0e081d70016092c02a41c1ab960c4a07cc00b06b2070407c43a78672024a1d2c80b07474f8c00543a184ea3b221cfcc65009e2e42000c21303920002170ce3d04d638ea002c00505c10e7600288c08737001454141df800a077a0b9c00502e5076600281d884170014105408d800a02321bcc00506f10e66002956e82c700140b1415d800a0572098c0050261074e00281d282f700140bd406f800a01ba0f6c00503d90e5e0028966872b00144a9424f800a093a1c7c00510c50b0e00282c2850f001414340b3800a02ca0b8c00502e1069e00281a68237001408d41cd800a07320fcc00503f1038600280e0871b00144984087800a021a010c00500410e2e00290c2871300148d34385800a24d21c0c0050fc10dfe0028d4a86fb00142644375800a18d21b6c00528a503d600280f486d700142334139800a04e21b3c00521990646002819086cb001421a42bf800a0afa1b0c00515f50d7e00288be84e30014138435d800a285a1abc00514110826002820886ab00145174353800a17021a7c00524a50d360028dda864f00141934331800a204a191c005257d0c7e002954485f70014a4442f1800a290216fc00512910b560029550858300142f842b7800a5d4a15ac0050a3d0ac60028d22855700149e842a9800a58ba151c0051a8d0a860029172853700147314293800a0f7a142c0051a9d09f600291ba84bf001490141cb800a072a12ec00511bd08d60028ea484670014750422f800a411a113c0051f91088e0028fec843b0014792421b800a40fa108c0050f89083e0029044841b00147fa41f1800a38920f5c00520a107a60028ea883cf00147c141b7800a370a0c3c005030d06ce0028322835700147f841a3800a3fba0ccc0051d45063e0028dd8831300148134183800a3832097c005063d04160028e0881f300141d240ab800a413204fc0051c4d01860028ff8808b00141d34001801605b403081ad000a002c0b68061218201141628213014a376c0e081c5013e00dca14818101563d5423081c3291a0004aa180e52e5e03e47fe81051fb903e613480f91d2604161588ab0815b09a4136800c815720f42ec96a5006e422407381072b32) (q (ReplayFast.packedGroup 6 0x6bc22b836f0732509408e80cb02c601ba045c00f003a019c8de87fd143a50dc0b2803d0f1607fc0b6859f039e048c13e832706da0ac413f8abf15622a1c56280db040d019e00e800f00ce06b40454095801e0594185801c8117003c00e80672ab21ff40764067801e1cbc00e81650f62013c00f8067014a1a5a033c2490f75013e3c5859f0716588a00ec01d007b012c007401d95662b1400e829d001e1e0c01e81c3009e29cc55f8ab10a6a455c04a810d05b2246455e91c7232613ba027c03d00362b1400e800f0b3e127c0608abd0116019a01ec1c3158a0a741a2803d001e013c04b80131c5e1cc455e909529ce232c8ad97f3157648f45434097958a0a740278499026e00f4c028a86812b14b40a1404f803a2afa01ec03d009e191a045d2b91fd22a52033cac5003a2a2456394e715a1013e01e8ac5003a0a74007859f003603045398ab1157e070c54e85350532019a01ecac5003a0a7455f81c315662a7414c803d150e054c53981d7247a2aea01ec00f027a539c16e8abd093e29ca00ec165001f022c558800f012e013c01e829d05b22b0c075959715c207249c4400f853a013c01e800f024e2b0c0b680eb039e007455e8599031603bc04a8abe803b2b0c01e804f053a025c07582f9127a007455f404f807a0a7416c8ac506922b0c3bd87410666452201eca73001e2a1c01e812b053a2b0c0e180c9156500f6095809702da007c01e859d009e07ea01ec29d15860ccc34c803d001a19ec582401d85b20d1c29885a727ae425408892b3012a00740af88cb10d6435c0e8842a81172b0c14e808b0266007c12280eb001e2a1c1878225018504ce55f800f0116073c093829d1586095c562829d1586003c04581cf05da1d2c1bb95ef05862acc54380c90385022e0998a7301160a740078ac3150e2afc0e1810b01d60c3c0cd4133811604ae1928abe8243007c1394097801e2a1a045c29d1586003c0e1808b01922a1a045cab302da04ac0fd400f853a003c0758abf001e022c51f800f01160dcc0168ac3036a29cc090809501de04cc04b803d1609025e04a80ef02665c8446888f7012e2ae2099c1670711025e34f84972c7d022e0da8a7302420b64086853515865c8446791c70266025407792010b62003c0b3893d128a250c00f8ae301160dec56f849103122af415587eb0d3e0e2456e941512da005c49480970532462a0c4c7472f8e520c2f581c903121d7c3f441b5adde003e15c8ac5158604841a487412e5a003c55f4121956204840b39289014e4cac0da81af062229cc55f81c3158a0c4c55d4121853a4cac0da8167251209740d781212cae29cc56181c9157e5c8446b81c324262a72161d62b04f60b0a197c3ed002505f633d817c83ef150400940c983ee0322189c4911e0a232c96442598de2091203dc25900f502261b1870a8003000404442f380020bca0ecc00103b10c4600088ba861f00044b743038002337216fc00105bd0bf600094f0839f00040e742f7800230ca174c00118690b6e0008ca2859700045da42c780023292162c00116b10af60008ce6855300045fd42a780022d6a152c001183d0a860008ca0853b000455a429380022cd2139c001102109c60008bb884cf00045db425f80022ef2125c0011711090e0008c3e847b0004656422f92560ffc0bd4213a18203f2105c92b031e060c082c253020907d67248e00839b13540f790ec839358c456141c5a91a070a095c1730b3a167c09541958106004a0bec3330019058620d8012821f125cac68f670599031e1be87030739014609480fd0c221a4a01ec69906660712009c1c30026054c01e401380a2004c01e80c72e9a3082063c0c7021e058416c8b3682c300f4009805102c22d340ca8a7282c300f4063801301d6311c14b81610666312a0b0c0c70a6a004c1c98885231e590c3fc8afe80a3004c01e80512116311a03ec2db2591014601e80132596312c063803d00a2043c00992012dde29ea01ec03d1715014601e8b8b0ff2004a01ec01302c200f40be8013018e1d1c03e8c8f019231ec02895cc82fb031c0e685b1068e004c3698747042607d40e495cd120e1a7c14b817d1886121c8878cfc83eb0734063820b042607d400d8191061e08bc4c381f71a0d08be0e680c717ea056465741f583ea07340638b6103ee2d32109c04b0025082e009894b0416098457f420b818e07341a3817c83ef0d1cb8241f5839a031c1a3829702210736009816181d6311a087c03d181d01f601e89fb04c2004a01ec03d0027004c626403d807a03ac03e8753055e031c62380c9184258ac028c69f018e241c0288c42819311241a18161065e1e045f882992ec2467c86b8873021e44d205cc343023d01f6b7f8c4a807b2e2c39a8ab68027004c01e807d227a311a03ecab70386032403e92c90922310c24285350b72425400d803d01722c7c0fa82d7178502e61498361017101f60e68c211196004c01e807d04122e2a0ebc4910ba6457496440c98386032459b81531715032659b81cd03ae03240fac0c7058e0d2c0e696c1195d075e24f8012839b004c01e94c68027073401e88c9002507360008c4b003e1f24408803d018e0ccc1334143852e019a009c01f007a07342c98de1018e150c62581f503ee004c0eb84c708ca082c51c8a3b19662f1467d807d065e050c5d889090e7e) (ReplayFast.packedGroup 6 0x12e425980130942121416b8097048a026404d94b711a223dc00096dd0129000619f82970001026e2ce828d2a221f7413987b1180a0a541c082a88133004c122833f0ce6026404d8001165e2fdc5c1832d15e5026e02e8633054e2c9c5b5825911ea2b3c14687dd16ed026629985fb07fe0dfa04bc02702da05acae880610076034c144409584521ba412240278012167404c8214801300ec25c8bbf014a00cc0038061037e012c25980130b3a4304013844f28ba577ca4a82150aea15bc0b68009125605ec1c083ff011a08dc045c933058a0cb45a8408982920a4c08f824a80e3327480940618066075416a838d02d22c8a02ac1d50b3a0e34127404b977e00ec25c82d1014a067c9fb95df06ad00ee01d804a809b40041ff900a809707f41cd403b803e2efc25887c70b3a25dc10a845f085e012c2b581fb0066078c01d8617039a075406c812904f20134a8284e901ca1bec205875f0481013630b81d5064209cc37d82810c39012e25882d080670754019804b098244240ea804b09822992025c03303aa16740fd821501aa517422e845f03c610c4042806b08ee43b2022c0fd01265d2c86c86650f4e26e2012cbe9057e2dfa00ac013097a003a004c61127ee0c742b9856d0af602ba003c00f000e00340448009004a004c02582d1002a599c0308705036608ca00ac015000e0b4402580250026002400680890126003c00d802700e2013418180e1008a182c3ae832100aa5a94322832880e3166429e8b52809b00940258015001e001c00482d1004e004c0068089009a061c02a875d008b003407b810107fe011202ac2ab06ea0c8429c404d800e0b44049800f285201340df854b2d4a20f41698125046e52aa026c015000e0b440499429001a0094025800f0012009c26185ab090a051409492ff009a06b42cf834f016901361688d1904e62da40b981b102a20d9c05c8300804f024c0948997014a0adc2ce8027064206fc9ce8a5304e6086497f8366802b001c00a800e809700940098009000e003404480cd03820ff4022c26d04650096003809300120114045860b004a195c0f04045801e12fc012c2450012001c0498129001a0094874809704f60532012c009000e024c0128237045a0532012c007001a04a432c816f012d002610f8007801203f4012800729ee001c0098009008a0234061809f07fe0152003c009004a03f430881d3072e003c25984bf099a1a5c34c809521ee01340658179000e0a3c084804b03b1001e012800f0966002407e84bf0d3201c43d890e126aa01343088a0f099a01148838007051a0804062929c809b0024012804d001d0116022800901fa19641b54045804a00240078045009b034c02d4045808a1d9403840458012009438080fd23c218440229103051901160128701001203f48f08045012a1844007801b046e1914160828d0cbe1b442509340808b0094380800901fa074c1cb800f00361a6448a919d24461154250804521ee01c411887590eca03a414680d3013601341c6802280ab04140c74025801204c401280550026070410583fd013f08cc129822680ab002407e836b0cb2015204ac7b500e1015604580258426002600786650012007c012808b01b2183c04e8697061a574422880ed039a0d72012c01f004a00e69fb804f0c2219941594025801e007c038802500720d74151805504e6027c0cb81bf0129027e3c8816d01e10256007801f00e2009401c80a50cca11542298a530022093202ac2a3089e11543d3831c8073007ca54869900e21ed4151835d0f4e5d2c12386650d2e002414d860f001e03b4a3f81770832004c06180950dba0912012c6650b8612dc1aa869880131814332800f00360024009801901b2037c13c809d0502574405b80bf0176044c01c87a5013e196432181a703c200940df8054813f003c0e380de8073181433280c70d3602840db80ec8033181438084b30d2d0026007803901b2032c03886650e0246743028697096e113c22994bf0ece027c12680190012045c0df8106813f19943028697014a4674b1180ed06ba05fc04c406788a203b201cc067001e0fe404e95d1016e199400d801f233a588c2ef803880cf18143328067013e1a5a033c00f177e0fe408e800f013a574405f8665013e4674033800a823b003c332870101a60d548ce40ed9462013c15140e38fb209ca04bc097041a1b8c0f540c38306030c0d54089830609b40c7403581b2022430780350dea027433295d10d3602fc15d87b10f6a028407192792c45038e06c8089013a5744332801b03b607d40ab871d1156078418d82a30af9036e05f800e81af51f400740cb81ae003a064c0e3001d031e37f860521cd030e1ff8222818301cc10e83fb0655027e04f80c6812f1b6436a81aa812b07c410783ff03d5022e20d839d002501be17282f2807b12fc009401d841e110c0f4400f803a003c2cf803d05f5019eaef9622807b003c00e878b02da167c0b28067143a013c037803d09b2479c04585af01e206340a5408b812a01ba01ec06f012a00740078067143a013c03780fd048e1a443449623237a1ff40b2803d0f1607fc0b681af08ae0dbc1cc8a7324f6047407390890046029c0d082790196053c0188365040a2a9c5548aab06262aba037c01d001e588c0338a1d009e46f43fe878b02da167ca1b808b0b5e)))) (q (q (ReplayFast.packedGroup 6 0x120203ac2d901d20d1c08680fb00ea03ec2c9811b02b6507a08dc52b0a6e005600a85c6821b019c61440b7813a00841cd80b7013e06a2074c027170d019e122804f8a6a0b640868001052e03a4027806706820cb4b078057000d019e0138bae809f013c02b806681bf0cbc23e400f81be003a06ec0dd001d027604e800e8137026c007403d807a003a042c085001d01b6036800e8227065400741118972003a084c4b7001d0416255800e81a7034c00740d581aa003a03bc077001d04060df800e81f7071c007406b80d6003a05bc0b7001d01a6034800e816302c400740cf819e003a013c027001d03e6000818481ef000418240f185ea03ea057c0af065503b62b7825a81d30d1c08840538002014a072c74b051503860a0828681b300040e240d180020c32063c0011029031600083028187000434a406f800201ba05fc0010d3102ee00089148027107c00940a5882e004a051c3cb0025027e1e78012813b12cc009409b894e004a04cc657002502160428012812f190c009406d80da004a045c3f10025020e1f780128103151c0094079800226e2033d7210a6a043416c9272809f0ccc003404d8322003a01ac65900250096040800e8043036400740198ade0852008c131042e09a41288e748017167c178400387420b82000c00f003e00d401080110b3e00040b182a300065d2c3d3833a80071e2c01280110002000c30286650d2e00d400d8165014a0cec3f6800b0cb6055c00c90b30812274406c81351b120c54148400b8546058c31186250c3e190c2068291062e03c400540258022000400186050cca1a5c01a809b019e09e404e80bb06be0594003833b0ece05740e18025060e0a5413781ba8003004400186050cca000434b40358006004404d81c7006a058c15180fd067607b406387a702f217b4078814b009a0214068404d802200d40b182a30006026c19d80fd018e1e9c0f6817901e2036413c8767047500d604d81bf0022000c302859f1b4208dc0008007218252a434b8397033e074c33190f70f6203b40bc90e10702022a014c41b002600a401a804d1c2100d61fd84011c1d00a620d8029002500ae20d8013000e00ac04f803507fa384c1318df8806b06f4801402b8836004c003802b006a10040ce804c806b0694003402b87f60ffc47340038022026c00180fd053619940158013067600d406a8703000e013c030c03307fe018419e404f8c1e114c34b40358022000c07e82a30b3e058cbc4833b0f4e5d2c01580130536052c1fd8033009e036413c80bf00ce00d42434061800e098c1348dd2809f000c14d802b0026052c1fd8033002203f4151859f02c60cec3d3974b00ce5e62019c04f0066051c742404f8466079c1328222809700c413b8049071e039c15a402b8006058c00880fd0546167c19d87a72e9600ac2598247094e046c518402b8056000c07e859f00220a8c0b1833b0f4e5d2c123841b01b202fc033811b01d900ae00180fd0b3e0044151816306761e9cba582470f62006c04d80d5019e01e40368083010a05d42be804f00561a44025811a8057006c07e82a302c65d2c123802302ea15f4332802a809f1a3c252811a80571a5c228839b01ce0e3c1b4812f0a8e2532001c0110c22000c04c80030022013c0cf802b096612fca54404f8006013c25f8096809f00443d88007000607bc308809b0b3e1e6401584b329521a5c1cb808d12560a1487b90c102f605e41c083c9112223fc2fc87268057000c20d83bb005500a68058e1307fa400a001c0110006364c0088001011a52a433980070052405c381830880070044000801303ba013c1fd83ff00c2028c001892b29521c0c70b82691bbd028e6c9801080c300446c98006809f00446c9802b80220004860800702f652a401487031d6e09a480440298022199406c809d009e0932008c09b0022004c0148093012a4304062803a80530044009809b038e0de42cf8093035a0b448608da100c2033438282f10eba00a416f802b0f121e1c21096a48023026c0e383790b3e004404982d10c16028c25f82f105be190c19440a38b3e024c86080c30022368404d81c705a206b409480d9111e027452482bb049a0b7c07c82108023026c0df80270b3e024c0d682d101c202141788011048202140038129014609dca11813e802304a4049859f0ebe030c1088011057503860948093035a0a7a062c3fb07fe033406a805180a2001a061c53b16a502d61318eee815f3bcc1318f12813f3e5c131900a8137006c02c8087063e0e340b481b8813302146bb404b817e129c0254097a182106a025c3ed08264d042a39610807700ec02580ad0445025609c80ad127e08d2030c00700960ff4028c155055a0b22025c03b015a09d4802403b9d0a3ad41358232806709a41378f6e804f06c41b082d701765134bb98525003e009c241820904fe1b1c0284027817606c40b3883505ae555c0d8808680133cf479f86d91e21000601d8453097212cc019802702d605b4ae880010416001c0bd801323c20ffc0464001804e05b40b595d100c205e401d84530012034c0df804b09721284259848500662efc16b8095000224ac0c140018002091404d82888003091400994b711a223dc339809700020a2204bc6332dba1ba204ac02702da05acae8806102f200ec22986730012034c0df804b177e) (q (ReplayFast.packedGroup 6 0x70a025c04b0385027e08781c2813b001406c4099859a070a02bc00500ad00e60e18005007100ce0e180050065025e45081c28063070c0028030812325840e1408d94ae070a045d0a70385021e4b681c2810700149aa4081800a028203cc793038501de3f381c280eb070c00294d280e746e40e1406f8d4e070a035c00505ed01a624581c280cf12540e14065892e070a030c6f1038501560028c56808f00140e1804702f9008e011808680230014000801102960244066401780e6005a027c6d329d9012e17c804e805b00b400b40478da602fa022c907002d00e636980c480671b4c8b840318da60c8a015c2fb002d007eae680168037531c00b40198f22005a009c16d002d003e1b48016800f0be40374005800a021c00d8013000a021c00780d700aa01d411f4005800a0354007809d000e0064049829b08a6018200cc00502220354003800f013a006400f8453007208ba00fc01900a20ffc860803a8033023401c8094802701ac059400f800200140848111013a003c305859d0026031c02380450252051417e80e321a24a940b6883d0429004e6d080070c1601bc000816d01c203e413982d0801f024c302801f01a203f2002c00f01f6006400f80970cbe000402282730b5a1f6c3ee800500ce4bca002c01b0b3a197c06380bb00f2019c07e8163029600cc14d807f000a00ac1fd80e700620204009404585a2031c19d4019803201942ce8215073625dc03b801f00d100662ce804b042a095400c839b02da007c86080448097025c0fc86650672003c04c80cf000203ec00d859d0116116c7a280f721b2012c148831506e209cc34693830df61a1c0418e4901e6052c01983fb053502660fc80cb0492025c04595df01ee00aa04bc21f08b9023e01b812d2211020e040808280d303440cf400f8036021c00780690165022e00f84510c1e167403c80d1211a03f203bc60f0c1204ea03ac0c901f901ce2d680a102da0c641a9406980d6003a033c60f0185019616895df0675016e1b8801680b3016419982e880b3000463040478c3e0bba011c085001d004e011808b008e004a004cf1100b2002402d805d8002007c9fb400980ba021cbc680090502021406e4009801204ec04c824480bb021c032806700d224dc1108665017e0464325805c80d305cc03280010122016a033c00100e605c413582511e7a0244781406580ca01cc1348e4e80cb016403290c100ce09ac0608da1000d019e5368f391b420ff46f5406583be016a02ec60f015e03041fd80b480af007c05f40538dca070a004c00914523c5c3728f48804b58ac00bc02500a6019407d8c29054a005c024c1130385005e0138017170d00f6353934a802f005c03280fb009230a4029806900ae4254465803d185d005e0e1806501f630a4024909511ae221c034802500a6009c14c963907220cfc908974900ca03ec6148049212a235c443806900a60a641c8833f24221604012853508e603bc15587eb0d3e30b400b801b00ae308c05b83888093015c034802500ca03ec61485350092014c013806714260b1c5d48c7d00ea2c7c62885b908e62c2c46588d701de017444382ab007a331c03b8261198900f609e93b70532029c01e802080ef1d2c00f82450532005c9a283908033158400c40758092019c63e874b004e2ea4509806900ca03ec6148053004a167403a805d010202740008cc5093603bc12a8215022e0e6c2b7809e80eb00940138049175201a403280fb00ee30a202bc069004a019407d8c290092009c02b8075175201de58585850002331203ac06900ca009c07d8c2900ae00942c08b0b170d01a6029802505ba0a92024c049019501960298203010d01260298203010e14f42cc912f0036014c10180f1004a049c06a80fd01261994b4286fb01da085403295430092023c051801f0645012602982030a7a03c42cc80d5012603f4332968500361bec07d8c2909aa01b402480471ade35f400f8767048a12646e4406580361bec29e84d504061cac27483350106023c024804701fe35ba029cbdd0036032c03b806b00ca166402981cb0b3214f45a983a680cb2f740658077003601ac0d4805700ca30a401280970a6e01a40c382150712035406785650afe308c2dc81c3184e124c4b688cf184a225c058847c80d32f740658077003601d4175874b004a049ca1281070896039ca7a405397ba032c03a85990a7a039432a823901fa014c049406581d203ec95e8109227a0194122806901d6309c6118c25185a228461740e9812e03ec95e8109227a0194122806901d6308c6128c2d09da30ba00ac59301f6005204bc067020a302a041c097010501d66058067803e03a403a8067054901d60c98245055e00942c980eb284601a407d8015257a042403a823d05b64cf4150407f8aca01fa078c1e32a265a44a48409f82d2027c011844b01e1044e02e84d1093218cc4678897238e101c1734105806a0bac0f98085048100560fb8014804b0094599406981f601062c98543020a171a01ec03d0489009600d804d0202061c077811b00ae0094034811317ba01040e18c271fca308a08dc2a502020c9403390a1181503c60458528819701bc00340b187c64a0c1974067804e30a400d8b87003e070c0338b33020201340c38c2702b22f7401280b08107020c05240b1819602c4078410d865e) (ReplayFast.packedGroup 5 0x2d4c0184007813a015c0068007005500660808395020201bc001925b119a01e401440158202000c0c38029003a03bc039400580ba014c020807d00cd000e02a809d00d6015c00680070026005402e8dad1b5e403480e81210032019406980d5012604a40018e150102001401f89570302020c76b803b005e01ec3ae875f283602541a6803900c63f72032c06b013a015c78a405d80ba0194029405581360042005c0a1001500f601e805480930124005404b8096002a03ec07d0015021605c800a80ff02f4005407b859e015203cc0f500a901d62818054808b021c02a402f808a00ba039d37900a901be2c1805480db011452e406b822a002a034c3470015019e0228c9480cb01a402a405f80ce015202ec06500a901660228c0280a701146934051808a34aa023c0451a65010e0228b70808301145b74037808a2d0a01ac04516e900a60228c68804701145e64021808a2e8200fc04517b100760228c6e803701145cb40118022015c0494011a182006c03f804100aa019c008401b80aa006c03580228037015401b801b00ce0cbc00e860b02c20294042806d29a1007600580550036019c010802900a6017c00e838700f600d4221801f206100d600f8e9c803b0154006801f003900a602a801b00ce010c7428445200a007c08680cf006a00a2021c0550036019c22084431d16007c74680431d1200d601a81e480430a0c17181608037006c02e804701b6023c01040478036007e308800100e9006e00d800b00aa007c0948383070e011c03d828304fe04ea023c055008e417200dc01b1d0d007e00f800c808f418c2238eae808b011c0054039869a08ac028401f80aa0664223821a8017002c02b8039000e0032005c00b00de03ac0a4400b80ae015400585b1014604843a3801f00aa00e400685b10016028c0908099119a228c0328583015a11342128747008a0162030c05500ca385464d80608037015417f900c8017006c005824280df006c121406b80ce002200dc01b00d60c94149406b8f9201aa00dc7c9003601ae00081210145006e07d801a8083036c06f401b804e006c00a806a8037015402080670036013c004401b80aa010400d859300de097c15e8073115a246c048802a80df015429b858b0ef601bc08582e900aa1694212807300f222a427f815b113d01be02a82cb011a01bc138808b012e099a020c04100d7006c3e4812100ae00e47a5401b8412006c0358351049501ae89e814900aa049c89e820900360194044405580d6000402a406b808e01aa00fc01f0d3e027a051c05705a102867f180a90345005e08181c2800b001400b404f83860014027403d807a))) (q (ReplayFast.packedGroup 3 0x2140068051235601fc0078066801b000c02f8009004e0044037925b1196229c002800b010a004c0908dc907ca01d401e80450d3e011c2cc853d0066005a005c0030046007c1f2803c800b01ac00880270012000c02f800b000a01d434f800d010a012c010400d80b600b2002c0270012049c002802300d2019a005c0110012000c024805f06ee003402c82eb001500360018009004e017c03a869f004a021400d4009801200d4036804d00290026001805f001a1194027803702020022006c06f0006496c466801900820034021807900060034008806f24b6234447b80d5013a01ac02b80610106024a006c5990a7a) (q (ReplayFast.packedGroup 1 0x3ec0034003803a01bc0028003013a01ac02b807701263c5431790c101aa01c2002c01d00220024013800300be01bc92d88cb114e001409080ab0016) (ReplayFast.packedGroup 0 0x80030b26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35438 : (runProg 6 (evenMask 217) (s35438,get4 s35438 0) p35438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h87 h88 h90 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3303 124),(R Z7667 u88 88),(R u1 Z3 1)⟩,⟨Z986,Z4492,Z986,Z986⟩,⟨Z1856,Z5384,Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6800,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z184,Z3616,(R Z7841 u64 64),Z184⟩,⟨(R u87 Z1190 87),(R Z4749 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,Z5661,Z2047,Z2047⟩,⟨(R u22 Z2754 22),(R (R Z6973 u70 70) u88 88),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u78 Z498 78),Z3854,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1477,(R Z4876 u8 8),Z1477,Z1477⟩,⟨(R u43 Z2218 43),Z5797,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2878,(R Z7323 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z710 78),Z4206,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1626,Z5198,Z1626,Z1626⟩,⟨(R u45 Z2330 45),(R Z6348 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3115 45),(R Z7452 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,Z7701,(R u65 Z32 65)⟩,⟨Z1004,Z4556,Z1004,Z1004⟩,⟨Z1889,(R (R Z5599 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2603 113),Z6851,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3671,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1278 u26 26),(R Z4788 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2079,Z5709,Z2079,Z2079⟩,⟨Z2789,(R Z7002 u70 70),Z2789,Z2789⟩⟩,⟨⟨(R u107 Z557 107),Z3898,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1514,(R (R Z4924 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u107 Z2237 107),Z5841,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2952,(R Z7358 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z755,(R (R Z4263 u26 26) u90 90),Z755,Z755⟩,⟨Z1667,Z5256,Z1667,Z1667⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6456 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3181 u64 64),(R (R Z7511 u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,Z7777,(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),Z4620,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1955,(R (R Z5617 u26 26) u90 90),Z1955,Z1955⟩,⟨Z2660,(R (R Z6905 u70 70) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z340 87),Z3733,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1388,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1388,Z1388⟩,⟨Z2095,Z5736,Z2095,Z2095⟩,⟨(R u87 Z2823 87),(R (R Z7033 u64 64) u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z599,(R Z4004 u8 8),Z599,Z599⟩,⟨Z1573,(R (R Z4987 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u107 Z2273 107),(R Z5984 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),(R (R Z7387 u16 16) u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4430 u26 26) u90 90),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1745,Z5277,Z1745,Z1745⟩,⟨Z2480,(R Z6597 u64 64),Z2480,Z2480⟩,⟨Z3207,(R (R Z7577 u64 64) u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3553,Z7803,(R Z164 u8 8)⟩,⟨(R u22 Z1105 22),Z4708,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z1994 u70 70),(R (R Z5636 u26 26) u90 90),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2712 113),(R Z6940 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z406,Z3774,Z406,Z406⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z4854 u8 8),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨Z2176,Z5767,Z2176,Z2176⟩,⟨Z2852,(R Z7289 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4072 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1605,Z5027,Z1605,Z1605⟩,⟨(R u109 Z2313 109),(R Z6257 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3093 124),Z7415,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z4452 u26 26) u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1782,(R (R Z5343 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3255,(R Z7644 u88 88),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3307 124),(R (R Z7672 u64 64) u88 88),(R u65 Z20 65)⟩,⟨Z992,Z4508,Z992,Z992⟩,⟨Z1863,Z5417,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6809,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4772 u8 8),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2051,Z5672,Z2051,Z2051⟩,⟨Z2768,(R (R Z6977 u70 70) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1494,(R Z4883 u8 8),Z1494,Z1494⟩,⟨(R u43 Z2224 43),Z5807,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u88 88),(R (R Z7333 u16 16) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4216,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R Z1646 u16 16),(R (R Z5237 u26 26) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 Z2335 45),Z6384,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3139 109),Z7457,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,Z7737,(R u1 Z37 1)⟩,⟨Z1008,Z4576,Z1008,Z1008⟩,⟨(R u45 Z1905 45),(R (R Z5603 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z315,Z3682,Z315,Z315⟩,⟨(R Z1301 u90 90),(R Z4794 u8 8),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2083,Z5713,Z2083,Z2083⟩,⟨Z2801,(R Z7006 u70 70),Z2801,Z2801⟩⟩,⟨⟨Z579,Z3930,Z579,Z579⟩,⟨Z1518,Z4936,Z1518,Z1518⟩,⟨(R u107 Z2241 107),Z5849,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2973 124),(R Z7365 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z774,Z4280,Z774,Z774⟩,⟨(R Z1675 u88 88),Z5262,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6464 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3188,(R Z7538 u64 64),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,Z7782,(R u65 Z117 65)⟩,⟨(R u87 Z1083 87),Z4636,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1964,(R (R Z5621 u26 26) u90 90),Z1964,Z1964⟩,⟨(R u124 Z2665 124),(R (R Z6919 u16 16) u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3756,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1407,(R Z4839 u8 8),Z1407,Z1407⟩,⟨Z2099,Z5743,Z2099,Z2099⟩,⟨Z2830,(R Z7114 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z608,(R Z4012 u8 8),Z608,Z608⟩,⟨Z1579,Z5000,Z1579,Z1579⟩,⟨(R u107 Z2277 107),(R Z6050 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7392 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4434 u26 26) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1755,Z5288,Z1755,Z1755⟩,⟨Z2484,(R Z6672 u64 64),Z2484,Z2484⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z172,Z3572,(R Z7811 u64 64),Z172⟩,⟨(R u22 Z1109 22),Z4720,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2006,(R (R Z5641 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3799,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,(R Z4859 u8 8),Z1447,Z1447⟩,⟨Z2201,Z5778,Z2201,Z2201⟩,⟨(R Z2861 u64 64),(R Z7297 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4088,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1609 87),Z5034,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2317 109),(R Z6268 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3097 124),(R Z7424 u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4456 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1801 43),(R (R Z5347 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2516 113),(R Z6774 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3262,(R (R Z7651 u64 64) u88 88),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3314,(R (R Z7677 u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z996,Z4524,Z996,Z996⟩,⟨Z1876,(R (R Z5590 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2555 113),(R Z6823 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z192,Z3637,Z192,Z192⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4776 u8 8),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2057,Z5682,Z2057,Z2057⟩,⟨Z2777,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z531 43),Z3878,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1500,(R Z4888 u8 8),Z1500,Z1500⟩,⟨(R u107 Z2228 107),Z5818,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u88 88),(R (R Z7337 u16 16) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4232,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5241 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),Z6410,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3147 109),(R Z7467 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7751,(R u65 Z63 65)⟩,⟨Z1019,Z4592,Z1019,Z1019⟩,⟨(R u109 Z1925 109),(R (R Z5608 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2634,Z6870,Z2634,Z2634⟩⟩,⟨⟨(R u87 Z329 87),Z3708,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1361,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1361,Z1361⟩,⟨Z2087,Z5720,Z2087,Z2087⟩,⟨Z2815,(R Z7012 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R Z588 u16 16),(R Z3982 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u22 Z1528 22),(R (R Z4979 u26 26) u90 90),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 Z2246 43),Z5859,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2984 124),(R Z7372 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u78 Z805 78),Z4312,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5267,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R (R Z6490 u64 64) u88 88),Z2435,Z2435⟩,⟨Z3195,(R Z7568 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z7788,(R u65 Z128 65)⟩,⟨(R u22 Z1097 22),Z4666,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1975,(R (R Z5626 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2670,(R (R Z6928 u16 16) u70 70),Z2670,Z2670⟩⟩,⟨⟨Z386,Z3761,Z386,Z386⟩,⟨Z1411,(R Z4844 u8 8),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5749,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2834,(R Z7215 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z613,(R Z4032 u8 8),Z613,Z613⟩,⟨Z1588,Z5006,Z1588,Z1588⟩,⟨(R u45 Z2301 45),(R Z6066 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),Z7401,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4440 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,Z5305,Z1771,Z1771⟩,⟨(R u49 Z2496 49),(R Z6708 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3235 u64 64),Z7603,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z176,Z3587,Z7819,Z176⟩,⟨(R u22 Z1113 22),(R Z4735 u8 8),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2017,(R (R Z5646 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2731,(R Z6963 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z463,Z3820,Z463,Z463⟩,⟨(R u124 Z1457 124),(R Z4864 u8 8),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2205,Z5784,Z2205,Z2205⟩,⟨(R Z2866 u64 64),(R Z7301 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4108,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1613 87),Z5045,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2322 109),Z6298,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3101 124),(R Z7428 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4466 u26 26) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1819 107),Z5358,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),Z6784,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3293,(R Z7655 u88 88),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3322,(R Z7682 u88 88),(R u65 Z28 65)⟩,⟨Z1000,Z4536,Z1000,Z1000⟩,⟨Z1885,(R (R Z5594 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u49 Z2576 49),Z6833,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3656,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1219,(R Z4782 u8 8),Z1219,Z1219⟩,⟨Z2066,Z5696,Z2066,Z2066⟩,⟨(R Z2784 u86 86),(R Z6995 u70 70),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u107 Z548 107),Z3883,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1507,(R Z4897 u8 8),Z1507,Z1507⟩,⟨(R u107 Z2233 107),Z5830,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4248,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1655,(R (R Z5246 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6430,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3158,(R Z7485 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,Z7770,(R u65 Z70 65)⟩,⟨Z1031,Z4605,Z1031,Z1031⟩,⟨Z1939,(R (R Z5612 u26 26) u90 90),Z1939,Z1939⟩,⟨(R Z2652 u60 60),(R Z6880 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z333,Z3715,Z333,Z333⟩,⟨Z1381,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1381,Z1381⟩,⟨Z2091,Z5727,Z2091,Z2091⟩,⟨Z2819,(R Z7023 u70 70),Z2819,Z2819⟩⟩,⟨⟨Z593,(R (R (R Z3997 u8 8) u26 26) u90 90),Z593,Z593⟩,⟨(R u78 Z1555 78),(R (R Z4983 u26 26) u90 90),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u107 Z2269 107),Z5868,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,(R Z7379 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z810,(R (R Z4424 u26 26) u90 90),Z810,Z810⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5272,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6552,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3202,(R Z7572 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z155,Z3505,(R Z7793 u64 64),Z155⟩,⟨(R u22 Z1101 22),Z4692,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1990,(R (R Z5631 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u124 Z2674 124),(R Z6936 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3765,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1419,(R Z4849 u8 8),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5757,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2844,Z7261,Z2844,Z2844⟩⟩,⟨⟨Z617,Z4056,Z617,Z617⟩,⟨(R u87 Z1600 87),Z5015,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2309 45),(R (R Z6100 u64 64) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3083 124),(R Z7411 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4448 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z5312,Z1778,Z1778⟩,⟨(R u113 Z2508 113),(R Z6722 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3239,(R Z7629 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z180,Z3610,Z7834,Z180⟩,⟨(R u87 Z1186 87),(R Z4741 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2025,Z5653,Z2025,Z2025⟩,⟨Z2748,(R Z6967 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3830,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1466,(R Z4870 u8 8),Z1466,Z1466⟩,⟨(R u43 Z2213 43),Z5791,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2871,(R (R Z7308 u16 16) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4201 u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1617,Z5052,Z1617,Z1617⟩,⟨(R u109 Z2326 109),Z6314,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,Z7440,Z3105,Z3105⟩⟩,⟨⟨Z970,Z4476,Z970,Z970⟩,⟨Z1837,Z5372,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6788,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3298,(R (R Z7659 u64 64) u88 88),Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3304,(R Z7668 u88 88),(R u1 Z8 1)⟩,⟨Z989,Z4496,Z989,Z989⟩,⟨Z1858,Z5401,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3617,Z7843,Z185⟩,⟨(R u87 Z1192 87),(R Z4750 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2048,Z5662,Z2048,Z2048⟩,⟨Z2755,(R (R Z6974 u70 70) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z500,Z3861,Z500,Z500⟩,⟨Z1489,(R Z4878 u8 8),Z1489,Z1489⟩,⟨(R u43 Z2221 43),Z5798,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2880,(R Z7326 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z713 78),Z4208,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1627,Z5203,Z1627,Z1627⟩,⟨(R u45 Z2331 45),Z6350,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3121 45),Z7454,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,Z7708,(R u65 Z34 65)⟩,⟨Z1005,Z4560,Z1005,Z1005⟩,⟨Z1890,(R (R Z5600 u26 26) u90 90),Z1890,Z1890⟩,⟨(R u113 Z2604 113),Z6852,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3672,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1279 u26 26),(R Z4789 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2080,Z5710,Z2080,Z2080⟩,⟨Z2790,(R Z7003 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z558 107),Z3906,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1515,Z4927,Z1515,Z1515⟩,⟨(R u107 Z2238 107),Z5842,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2963,(R Z7362 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z767,Z4268,Z767,Z767⟩,⟨Z1670,Z5257,Z1670,Z1670⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6458 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3182 u64 64),Z7526,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,Z7778,(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),Z4624,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1956,(R (R Z5618 u26 26) u90 90),Z1956,Z1956⟩,⟨(R u124 Z2662 124),(R Z6908 u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z341,Z3735,Z341,Z341⟩,⟨Z1389,(R (R (R Z4836 u8 8) u26 26) u90 90),Z1389,Z1389⟩,⟨Z2096,Z5738,Z2096,Z2096⟩,⟨Z2827,(R (R Z7035 u64 64) u70 70),Z2827,Z2827⟩⟩,⟨⟨Z602,(R Z4005 u8 8),Z602,Z602⟩,⟨Z1575,(R (R Z4989 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5992,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u43 Z3019 43),(R Z7388 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4431 u26 26) u90 90),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1748,Z5279,Z1748,Z1748⟩,⟨Z2481,(R Z6598 u64 64),Z2481,Z2481⟩,⟨Z3208,Z7584,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z165,Z3555,Z7804,Z165⟩,⟨(R u22 Z1106 22),Z4714,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1995 u70 70),(R (R Z5637 u26 26) u90 90),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2713 113),(R Z6941 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3793,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1444,(R Z4855 u8 8),Z1444,Z1444⟩,⟨Z2177,Z5768,Z2177,Z2177⟩,⟨Z2853,(R Z7293 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u45 Z637 45),Z4076,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u87 Z1606 87),Z5029,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2314 109),(R Z6258 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3094 124),Z7419,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4453 u26 26) u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1784,(R (R Z5344 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2513 113),Z6758,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3258,(R Z7646 u88 88),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3308 124),(R Z7673 u88 88),(R u65 Z21 65)⟩,⟨Z993,Z4512,Z993,Z993⟩,⟨Z1866,(R (R Z5587 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4773 u8 8),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2052,Z5674,Z2052,Z2052⟩,⟨Z2771,(R (R Z6978 u70 70) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u43 Z519 43),Z3874,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1496,(R Z4884 u8 8),Z1496,Z1496⟩,⟨(R u43 Z2225 43),Z5810,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2889 u88 88),(R (R Z7334 u16 16) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z720 78),Z4218,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R Z1647 u64 64),(R (R Z5238 u26 26) u90 90),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2337 45),(R Z6402 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3141 109),(R Z7460 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,(R Z7740 u64 64),(R u1 Z39 1)⟩,⟨Z1009,Z4584,Z1009,Z1009⟩,⟨Z1913,(R (R Z5604 u26 26) u90 90),Z1913,Z1913⟩,⟨(R u113 Z2617 113),Z6858,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z318,Z3683,Z318,Z318⟩,⟨(R Z1304 u90 90),(R Z4795 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2084,Z5715,Z2084,Z2084⟩,⟨Z2804,(R Z7007 u70 70),Z2804,Z2804⟩⟩,⟨⟨Z581,Z3970,Z581,Z581⟩,⟨Z1519,(R (R Z4939 u26 26) u90 90),Z1519,Z1519⟩,⟨Z2242,Z5852,Z2242,Z2242⟩,⟨(R u124 Z2975 124),(R Z7366 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z775,Z4284,Z775,Z775⟩,⟨(R Z1676 u88 88),Z5263,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6476 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3189,(R Z7545 u64 64),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,Z7783,(R u65 Z118 65)⟩,⟨(R u87 Z1084 87),Z4644,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1965,(R (R Z5623 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2667,(R (R (R Z6920 u16 16) u70 70) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z346 87),Z3758,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1408,(R Z4841 u8 8),Z1408,Z1408⟩,⟨Z2100,Z5745,Z2100,Z2100⟩,⟨(R u87 Z2831 87),Z7141,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z609,(R Z4014 u8 8),Z609,Z609⟩,⟨Z1582,Z5002,Z1582,Z1582⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6052 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7394 u16 16) u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z820,(R (R Z4436 u26 26) u90 90),Z820,Z820⟩,⟨Z1768,Z5290,Z1768,Z1768⟩,⟨Z2485,(R Z6686 u64 64),Z2485,Z2485⟩,⟨Z3226,Z7599,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z173,Z3578,(R Z7814 u64 64),Z173⟩,⟨(R u22 Z1110 22),Z4730,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2009,(R (R Z5642 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u113 Z2720 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3800,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1448 124),(R Z4860 u8 8),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2202,Z5779,Z2202,Z2202⟩,⟨(R Z2862 u64 64),(R Z7298 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4092,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1610,Z5037,Z1610,Z1610⟩,⟨(R u109 Z2319 109),(R Z6278 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3098 124),(R Z7425 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4462 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 Z1802 43),(R (R Z5348 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2517 113),(R Z6775 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,(R Z7652 u88 88),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R Z7678 u88 88),(R u65 Z25 65)⟩,⟨Z997,Z4530,Z997,Z997⟩,⟨Z1877,(R (R Z5591 u26 26) u90 90),Z1877,Z1877⟩,⟨(R u113 Z2556 113),(R Z6824 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z193,Z3639,Z193,Z193⟩,⟨(R u22 Z1212 22),(R Z4777 u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2060,Z5685,Z2060,Z2060⟩,⟨Z2781,(R Z6988 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z542 107),Z3880,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1501,(R Z4890 u8 8),Z1501,Z1501⟩,⟨(R u107 Z2229 107),Z5819,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2893,(R (R Z7338 u16 16) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z724,Z4236,Z724,Z724⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5242 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6414,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3150 109),Z7468,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,Z7755,(R u65 Z64 65)⟩,⟨Z1025,Z4596,Z1025,Z1025⟩,⟨(R u109 Z1930 109),(R (R Z5609 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,Z6871,Z2647,Z2647⟩⟩,⟨⟨Z330,Z3710,Z330,Z330⟩,⟨Z1362,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1362,Z1362⟩,⟨Z2088,Z5721,Z2088,Z2088⟩,⟨Z2816,(R (R Z7015 u64 64) u70 70),Z2816,Z2816⟩⟩,⟨⟨(R Z590 u16 16),(R Z3983 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u22 Z1534 22),(R (R Z4980 u26 26) u90 90),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u43 Z2247 43),Z5862,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2986 124),(R Z7373 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4421 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5268,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2446,(R (R Z6492 u64 64) u88 88),Z2446,Z2446⟩,⟨Z3197,(R Z7569 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,(R Z7790 u64 64),(R u65 Z130 65)⟩,⟨(R u22 Z1098 22),Z4676,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1981,(R (R Z5627 u26 26) u90 90),Z1981,Z1981⟩,⟨(R u124 Z2671 124),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z388,Z3762,Z388,Z388⟩,⟨Z1412,(R Z4845 u8 8),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5753,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2840,Z7218,Z2840,Z2840⟩⟩,⟨⟨Z614,(R Z4036 u8 8),Z614,Z614⟩,⟨Z1591,Z5007,Z1591,Z1591⟩,⟨(R u45 Z2306 45),(R Z6068 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3044 107),Z7402,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4442 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5306,Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R Z6716 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3236 u64 64),(R Z7604 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z177,Z3589,(R Z7829 u64 64),Z177⟩,⟨(R u22 Z1114 22),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2018,(R (R Z5648 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2734,(R Z6964 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,⟨(R u124 Z1458 124),(R Z4866 u8 8),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2206,Z5785,Z2206,Z2206⟩,⟨Z2867,(R Z7302 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u109 Z660 109),Z4116,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1614,Z5047,Z1614,Z1614⟩,⟨(R u109 Z2323 109),(R Z6302 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3102 124),(R Z7429 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z4467 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1827 107),Z5363,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6785,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3295 124),(R Z7656 u88 88),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3323,(R Z7683 u88 88),(R u65 Z29 65)⟩,⟨Z1001,Z4540,Z1001,Z1001⟩,⟨Z1886,(R (R Z5596 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R Z6847 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3658,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4783 u8 8),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2076,Z5700,Z2076,Z2076⟩,⟨(R Z2785 u86 86),(R Z6997 u70 70),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u107 Z551 107),Z3884,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1509,(R Z4899 u8 8),Z1509,Z1509⟩,⟨(R u107 Z2234 107),Z5831,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4252,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1661,Z5247,Z1661,Z1661⟩,⟨(R u109 Z2363 109),Z6434,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3176,(R Z7502 u88 88),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,Z7772,(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),Z4607,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1943,(R (R Z5613 u26 26) u90 90),Z1943,Z1943⟩,⟨(R Z2653 u60 60),(R (R Z6889 u70 70) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u87 Z334 87),Z3716,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1382,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1382,Z1382⟩,⟨Z2092,Z5728,Z2092,Z2092⟩,⟨(R u87 Z2820 87),(R Z7027 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z594,(R (R (R Z3998 u8 8) u26 26) u90 90),Z594,Z594⟩,⟨(R u78 Z1561 78),(R (R Z4984 u26 26) u90 90),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u107 Z2270 107),Z5871,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3011 43),(R (R Z7382 u16 16) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z811,(R (R Z4426 u26 26) u90 90),Z811,Z811⟩,⟨Z1731,Z5273,Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),Z6572,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3204,(R Z7573 u88 88),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z156,Z3506,(R Z7795 u64 64),Z156⟩,⟨(R u22 Z1102 22),Z4696,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1991 u70 70),(R (R Z5632 u26 26) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2677,(R Z6937 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3767,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1421,(R Z4850 u8 8),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5763,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2846,(R Z7264 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,⟨Z1602,Z5016,Z1602,Z1602⟩,⟨(R u45 Z2310 45),Z6182,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3085 124),Z7412,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4449 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R (R Z5340 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R Z6725 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3242,(R Z7634 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z181,Z3613,Z7837,Z181⟩,⟨(R u87 Z1187 87),(R Z4742 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,Z5654,Z2043,Z2043⟩,⟨(R u22 Z2749 22),(R Z6969 u70 70),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u78 Z486 78),Z3831,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1467,(R Z4871 u8 8),Z1467,Z1467⟩,⟨(R u43 Z2214 43),Z5792,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,(R Z7310 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4202 u26 26) u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1618 87),Z5053,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2327 109),Z6316,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3108 45),Z7444,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 Z979 87),Z4478,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1849,Z5376,Z1849,Z1849⟩,⟨(R u49 Z2525 49),(R Z6792 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3299,(R Z7661 u88 88),Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3305,(R Z7669 u88 88),(R u1 Z18 1)⟩,⟨Z990,Z4498,Z990,Z990⟩,⟨Z1859,Z5408,Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R Z6805 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z186,Z3618,(R Z7845 u64 64),Z186⟩,⟨(R u87 Z1193 87),(R Z4768 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,Z5667,Z2049,Z2049⟩,⟨Z2762,(R (R Z6975 u70 70) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z503 78),Z3866,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1490,(R Z4879 u8 8),Z1490,Z1490⟩,⟨(R u43 Z2222 43),Z5800,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2883,(R Z7328 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z716 78),Z4212,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1630,(R (R Z5235 u26 26) u90 90),Z1630,Z1630⟩,⟨(R u45 Z2332 45),(R Z6356 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3134 109),Z7455,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R Z7729 u64 64),Z35⟩,⟨Z1006,Z4568,Z1006,Z1006⟩,⟨(R u45 Z1892 45),(R (R Z5601 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3675,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1292,(R Z4791 u8 8),Z1292,Z1292⟩,⟨Z2081,Z5711,Z2081,Z2081⟩,⟨Z2793,(R Z7004 u70 70),Z2793,Z2793⟩⟩,⟨⟨Z559,Z3910,Z559,Z559⟩,⟨Z1516,Z4928,Z1516,Z1516⟩,⟨(R u107 Z2239 107),Z5843,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7363 u16 16),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z772,Z4272,Z772,Z772⟩,⟨(R Z1672 u88 88),Z5258,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6460 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3184 u64 64),(R Z7530 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,Z7779,(R u65 Z115 65)⟩,⟨Z1042,Z4628,Z1042,Z1042⟩,⟨Z1959,(R (R Z5619 u26 26) u90 90),Z1959,Z1959⟩,⟨(R u124 Z2663 124),(R Z6913 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3737,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1391,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1391,Z1391⟩,⟨Z2097,Z5741,Z2097,Z2097⟩,⟨(R u87 Z2828 87),(R Z7064 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z603,(R Z4006 u8 8),Z603,Z603⟩,⟨Z1576,(R (R Z4990 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u107 Z2275 107),(R Z6042 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7389 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u78 Z817 78),(R (R Z4432 u26 26) u90 90),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1749,Z5281,Z1749,Z1749⟩,⟨Z2482,(R Z6600 u64 64),Z2482,Z2482⟩,⟨Z3209,Z7593,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3559,Z7805,(R Z166 u8 8)⟩,⟨(R u22 Z1107 22),Z4716,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1996,(R (R Z5638 u26 26) u90 90),Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z6942 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1445,(R Z4857 u8 8),Z1445,Z1445⟩,⟨Z2178,Z5770,Z2178,Z2178⟩,⟨Z2856,(R Z7294 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u45 Z638 45),Z4080,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u87 Z1607 87),Z5031,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2315 109),(R Z6262 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3095 124),(R Z7422 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4454 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1789 43),(R (R Z5345 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R Z6764 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3260,(R Z7647 u88 88),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3309 124),(R Z7674 u88 88),(R u65 Z22 65)⟩,⟨Z994,Z4516,Z994,Z994⟩,⟨Z1873,(R (R Z5588 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2553 113),(R Z6820 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z190,Z3633,Z190,Z190⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4774 u8 8),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2054,Z5675,Z2054,Z2054⟩,⟨Z2772,(R (R Z6979 u70 70) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z522 43),Z3875,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1497,(R Z4885 u8 8),Z1497,Z1497⟩,⟨(R u107 Z2226 107),Z5813,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u88 88),(R (R Z7335 u16 16) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4220,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5239 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),(R Z6404 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),Z7463,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,Z7748,(R u1 Z42 1)⟩,⟨Z1017,Z4588,Z1017,Z1017⟩,⟨(R u109 Z1918 109),(R (R Z5606 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,(R Z6862 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3684,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1305 u90 90),(R Z4797 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2085,Z5716,Z2085,Z2085⟩,⟨(R Z2809 u23 23),(R (R Z7008 u64 64) u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z586 u16 16),(R Z3976 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u22 Z1521 22),Z4942,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2243 43),Z5856,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2978,(R Z7367 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z776,Z4292,Z776,Z776⟩,⟨(R Z1677 u88 88),Z5264,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6478 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3191,(R Z7563 u64 64),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R Z7786 u64 64),(R u65 Z125 65)⟩,⟨(R Z1093 u86 86),Z4648,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1967,(R (R Z5624 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u124 Z2668 124),(R (R Z6923 u16 16) u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z348,Z3759,Z348,Z348⟩,⟨Z1409,(R Z4842 u8 8),Z1409,Z1409⟩,⟨Z2101,Z5746,Z2101,Z2101⟩,⟨(R u87 Z2832 87),(R Z7144 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z610,(R Z4016 u8 8),Z610,Z610⟩,⟨Z1584,Z5003,Z1584,Z1584⟩,⟨(R u45 Z2299 45),(R (R Z6054 u70 70) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),(R (R Z7396 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z821,(R (R Z4437 u26 26) u90 90),Z821,Z821⟩,⟨Z1769,Z5296,Z1769,Z1769⟩,⟨Z2486,(R Z6697 u64 64),Z2486,Z2486⟩,⟨(R Z3232 u64 64),Z7600,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z174,Z3581,(R Z7816 u64 64),Z174⟩,⟨(R u22 Z1111 22),Z4732,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2012,(R (R Z5643 u26 26) u90 90),Z2012,Z2012⟩,⟨(R u113 Z2725 113),(R Z6961 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z455,Z3810,Z455,Z455⟩,⟨(R u124 Z1449 124),(R Z4862 u8 8),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2203,Z5781,Z2203,Z2203⟩,⟨(R Z2864 u64 64),(R Z7299 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4100,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1611,Z5038,Z1611,Z1611⟩,⟨(R u109 Z2320 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3099 124),(R Z7426 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4464 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1815 107),(R (R Z5350 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),Z6779,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3291 124),(R Z7653 u88 88),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R Z7679 u88 88),(R u65 Z26 65)⟩,⟨Z998,Z4532,Z998,Z998⟩,⟨Z1879,(R (R Z5592 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2557 113),(R Z6825 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3653,Z194,Z194⟩,⟨(R u22 Z1214 22),(R Z4779 u8 8),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2061,Z5691,Z2061,Z2061⟩,⟨(R Z2782 u86 86),(R Z6992 u70 70),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u107 Z545 107),Z3881,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1503,(R Z4894 u8 8),Z1503,Z1503⟩,⟨(R u107 Z2230 107),Z5821,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z738,Z4240,Z738,Z738⟩,⟨Z1652,(R (R Z5243 u26 26) u90 90),Z1652,Z1652⟩,⟨(R u109 Z2360 109),Z6416,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3151 109),Z7469,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R Z7765 u64 64),(R u65 Z65 65)⟩,⟨Z1029,Z4600,Z1029,Z1029⟩,⟨(R u109 Z1931 109),(R (R Z5610 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2650 u60 60),Z6872,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z331,Z3712,Z331,Z331⟩,⟨Z1365,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1365,Z1365⟩,⟨Z2089,Z5723,Z2089,Z2089⟩,⟨(R u87 Z2817 87),(R Z7018 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z591 u16 16),(R Z3984 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u78 Z1548 78),(R (R Z4981 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2249 43),Z5864,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2989,(R Z7374 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4422 u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5270,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),Z6536,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3198,(R Z7570 u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z139,Z3500,Z7791,Z139⟩,⟨(R u22 Z1099 22),Z4680,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1983,(R (R Z5628 u26 26) u90 90),Z1983,Z1983⟩,⟨(R u124 Z2672 124),(R Z6933 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z397,Z3763,Z397,Z397⟩,⟨Z1413,(R Z4847 u8 8),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5754,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R Z7229 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z615,(R Z4044 u8 8),Z615,Z615⟩,⟨(R Z1598 u23 23),Z5008,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 Z2307 45),(R Z6086 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3045 107),Z7406,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4444 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,Z5308,Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R Z6718 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3237,Z7608,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z178,Z3591,(R Z7831 u64 64),Z178⟩,⟨(R u22 Z1115 22),(R Z4739 u8 8),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2020,(R (R Z5649 u26 26) u90 90),Z2020,Z2020⟩,⟨Z2736,(R Z6965 u70 70),Z2736,Z2736⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3826,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u124 Z1459 124),(R Z4867 u8 8),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2210 43),Z5788,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2868,(R Z7303 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u109 Z663 109),Z4120,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1615 87),Z5049,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2324 109),(R Z6304 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3103 124),(R Z7430 u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4468 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1828 107),Z5364,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z6786,Z2522,Z2522⟩,⟨(R u124 Z3296 124),(R Z7657 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3324,(R (R Z7684 u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z1002,Z4548,Z1002,Z1002⟩,⟨Z1887,(R (R Z5597 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u49 Z2588 49),Z6849,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3660,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R (R (R Z4786 u8 8) u26 26) u90 90),Z1254,Z1254⟩,⟨Z2077,Z5701,Z2077,Z2077⟩,⟨(R Z2786 u86 86),(R Z6998 u70 70),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u107 Z554 107),Z3885,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1510,(R Z4900 u8 8),Z1510,Z1510⟩,⟨(R u107 Z2235 107),Z5834,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,(R Z7353 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4261 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1663,Z5248,Z1663,Z1663⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6442,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3179 u64 64),(R Z7503 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3415,(R Z7775 u64 64),(R Z87 u70 70)⟩,⟨(R Z1037 u88 88),Z4608,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1944,(R (R Z5615 u26 26) u90 90),Z1944,Z1944⟩,⟨(R Z2654 u60 60),(R Z6897 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z335,Z3719,Z335,Z335⟩,⟨Z1383,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1383,Z1383⟩,⟨Z2093,Z5730,Z2093,Z2093⟩,⟨Z2821,(R (R Z7030 u64 64) u70 70),Z2821,Z2821⟩⟩,⟨⟨Z596,(R (R (R Z3999 u8 8) u26 26) u90 90),Z596,Z596⟩,⟨(R (R Z1567 u86 86) u90 90),(R (R Z4985 u26 26) u90 90),(R (R Z1567 u86 86) u90 90),(R (R Z1567 u86 86) u90 90)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5972,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u43 Z3015 43),(R Z7384 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z812,(R (R Z4428 u26 26) u90 90),Z812,Z812⟩,⟨Z1742,Z5275,Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),Z6586,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3205,(R Z7574 u88 88),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z161,Z3545,Z7797,Z161⟩,⟨(R u22 Z1103 22),Z4702,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z1992 u70 70),(R (R Z5633 u26 26) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2682 49),(R Z6938 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3769,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1430,(R Z4851 u8 8),Z1430,Z1430⟩,⟨Z2155,Z5764,Z2155,Z2155⟩,⟨Z2847,(R Z7271 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4069 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1603 87),Z5020,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2311 45),(R (R Z6246 u16 16) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3089 124),Z7413,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z883,(R (R Z4450 u26 26) u90 90),Z883,Z883⟩,⟨Z1780,(R (R Z5341 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R Z6727 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3246,(R Z7639 u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z182,Z3614,Z7838,Z182⟩,⟨(R u87 Z1188 87),(R Z4743 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,Z5657,Z2044,Z2044⟩,⟨(R u22 Z2750 22),(R (R Z6970 u64 64) u70 70),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u78 Z492 78),Z3842,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1468,(R Z4872 u8 8),Z1468,Z1468⟩,⟨(R u43 Z2216 43),Z5794,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2874,(R Z7316 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4203 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1621,Z5056,Z1621,Z1621⟩,⟨(R u109 Z2328 109),Z6332,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3111 45),Z7448,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u87 Z980 87),Z4480,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1850,Z5377,Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R Z6794 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3301 124),(R Z7663 u88 88),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3306,(R Z7671 u88 88),(R u65 Z19 65)⟩,⟨Z991,Z4500,Z991,Z991⟩,⟨Z1862,Z5411,Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R Z6806 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z187,Z3619,(R Z7850 u64 64),Z187⟩,⟨(R u87 Z1194 87),(R (R (R Z4771 u8 8) u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,Z5671,Z2050,Z2050⟩,⟨Z2763,(R (R Z6976 u70 70) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z509 u90 90),Z3868,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1493,(R Z4882 u8 8),Z1493,Z1493⟩,⟨(R u43 Z2223 43),Z5805,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2887,(R (R Z7331 u16 16) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4214,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1636,(R (R Z5236 u26 26) u90 90),Z1636,Z1636⟩,⟨(R u45 Z2334 45),Z6364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3137 109),Z7456,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,Z7735,(R u1 Z36 1)⟩,⟨Z1007,Z4572,Z1007,Z1007⟩,⟨(R u45 Z1904 45),(R (R Z5602 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2614 113),(R Z6855 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3680,Z300,Z300⟩,⟨Z1293,(R Z4792 u8 8),Z1293,Z1293⟩,⟨Z2082,Z5712,Z2082,Z2082⟩,⟨Z2795,(R Z7005 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z565,Z3926,Z565,Z565⟩,⟨Z1517,Z4932,Z1517,Z1517⟩,⟨(R u107 Z2240 107),Z5845,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7364 u16 16),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z773,Z4276,Z773,Z773⟩,⟨(R Z1673 u88 88),Z5259,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6462 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3186,Z7535,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R Z7781 u64 64),(R u65 Z116 65)⟩,⟨(R u87 Z1082 87),Z4632,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1962,(R (R Z5620 u26 26) u90 90),Z1962,Z1962⟩,⟨Z2664,(R (R Z6917 u16 16) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z344,Z3739,Z344,Z344⟩,⟨Z1394,(R Z4838 u8 8),Z1394,Z1394⟩,⟨Z2098,Z5742,Z2098,Z2098⟩,⟨(R u87 Z2829 87),(R Z7109 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z605,(R Z4008 u8 8),Z605,Z605⟩,⟨Z1578,Z4997,Z1578,Z1578⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6044 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7391 u16 16) u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4433 u26 26) u90 90),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1754,Z5283,Z1754,Z1754⟩,⟨Z2483,(R Z6626 u64 64),Z2483,Z2483⟩,⟨Z3210,Z7597,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3560,(R Z7807 u64 64),(R Z167 u8 8)⟩,⟨(R u22 Z1108 22),Z4718,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2003,(R (R Z5639 u26 26) u90 90),Z2003,Z2003⟩,⟨(R u113 Z2718 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3795,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1446 124),(R Z4858 u8 8),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2195,Z5772,Z2195,Z2195⟩,⟨Z2859,(R (R Z7295 u16 16) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4084,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1608,Z5032,Z1608,Z1608⟩,⟨(R u109 Z2316 109),(R Z6264 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3096 124),(R Z7423 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z4455 u26 26) u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u43 Z1792 43),(R (R Z5346 u26 26) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2515 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3261,(R Z7648 u88 88),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3310,(R Z7675 u88 88),(R u65 Z23 65)⟩,⟨Z995,Z4520,Z995,Z995⟩,⟨Z1875,(R (R Z5589 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2554 113),(R Z6822 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z191,Z3635,Z191,Z191⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4775 u8 8),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2055,Z5678,Z2055,Z2055⟩,⟨Z2774,(R (R Z6980 u70 70) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u43 Z525 43),Z3876,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1499,(R Z4887 u8 8),Z1499,Z1499⟩,⟨(R u107 Z2227 107),Z5816,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2891 u88 88),(R (R Z7336 u16 16) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4224,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5240 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z6406,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3145 109),Z7464,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,Z7750,(R u1 Z44 1)⟩,⟨Z1018,Z4590,Z1018,Z1018⟩,⟨(R u109 Z1924 109),(R (R Z5607 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,Z6863,Z2628,Z2628⟩⟩,⟨⟨Z328,Z3707,Z328,Z328⟩,⟨Z1360,(R Z4798 u8 8),Z1360,Z1360⟩,⟨Z2086,Z5719,Z2086,Z2086⟩,⟨(R Z2810 u23 23),(R Z7010 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z587 u16 16),(R Z3981 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1523,Z4947,Z1523,Z1523⟩,⟨(R u43 Z2244 43),Z5858,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2983 124),(R (R Z7369 u16 16) u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u78 Z804 78),Z4308,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1678,Z5266,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6480 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3193,(R Z7567 u88 88),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7787,(R u65 Z127 65)⟩,⟨(R u22 Z1096 22),Z4656,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1972,(R (R Z5625 u26 26) u90 90),Z1972,Z1972⟩,⟨(R u124 Z2669 124),(R (R Z6926 u16 16) u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z384,Z3760,Z384,Z384⟩,⟨Z1410,(R Z4843 u8 8),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5748,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),(R Z7184 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z612,(R Z4020 u8 8),Z612,Z612⟩,⟨Z1585,Z5004,Z1585,Z1585⟩,⟨(R u45 Z2300 45),(R (R Z6056 u70 70) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),(R Z7399 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z828,(R (R Z4438 u26 26) u90 90),Z828,Z828⟩,⟨Z1770,Z5303,Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R Z6698 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),Z7601,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3582,(R Z7817 u64 64),Z175⟩,⟨(R u22 Z1112 22),(R Z4734 u8 8),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2015,(R (R Z5645 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u113 Z2726 113),(R Z6962 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z3818,Z459,Z459⟩,⟨Z1456,(R Z4863 u8 8),Z1456,Z1456⟩,⟨Z2204,Z5782,Z2204,Z2204⟩,⟨(R Z2865 u64 64),(R Z7300 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4104,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1612 87),Z5040,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2321 109),Z6296,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3100 124),(R Z7427 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z960,(R (R Z4465 u26 26) u90 90),Z960,Z960⟩,⟨(R u107 Z1818 107),(R (R Z5351 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z6781 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3292,(R Z7654 u88 88),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,(R (R Z7681 u64 64) u88 88),(R u65 Z27 65)⟩,⟨Z999,Z4534,Z999,Z999⟩,⟨Z1884,(R (R Z5593 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u113 Z2558 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3654,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1216 22),(R Z4780 u8 8),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2063,Z5693,Z2063,Z2063⟩,⟨(R Z2783 u86 86),(R Z6994 u70 70),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u107 Z547 107),Z3882,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1506,(R Z4896 u8 8),Z1506,Z1506⟩,⟨(R u107 Z2232 107),Z5828,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4246,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1654,(R (R Z5245 u26 26) u90 90),Z1654,Z1654⟩,⟨(R u109 Z2361 109),Z6422,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3153,Z7474,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,Z7769,(R u65 Z69 65)⟩,⟨Z1030,Z4604,Z1030,Z1030⟩,⟨(R u109 Z1936 109),(R (R Z5611 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2651,(R Z6873 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z332 87),Z3713,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1371,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1371,Z1371⟩,⟨Z2090,Z5724,Z2090,Z2090⟩,⟨Z2818,(R (R Z7021 u64 64) u70 70),Z2818,Z2818⟩⟩,⟨⟨Z592,(R Z3988 u8 8),Z592,Z592⟩,⟨Z1549,(R (R Z4982 u26 26) u90 90),Z1549,Z1549⟩,⟨(R u43 Z2251 43),Z5865,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2997 u90 90),(R (R Z7376 u16 16) u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z808,(R (R Z4423 u26 26) u90 90),Z808,Z808⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5271,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),Z6540,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3199,(R Z7571 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z7792,Z141⟩,⟨(R u22 Z1100 22),Z4688,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1986,(R (R Z5630 u26 26) u90 90),Z1986,Z1986⟩,⟨Z2673,(R (R Z6934 u70 70) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3764,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1418,(R Z4848 u8 8),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5755,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,(R Z7234 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z616,(R Z4048 u8 8),Z616,Z616⟩,⟨Z1599,Z5011,Z1599,Z1599⟩,⟨(R u45 Z2308 45),(R (R Z6098 u64 64) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3082 124),(R Z7410 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4446 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,Z5309,Z1775,Z1775⟩,⟨(R u113 Z2507 113),(R (R Z6719 u70 70) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3238,(R Z7611 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z179,Z3595,Z7833,Z179⟩,⟨(R u87 Z1185 87),(R Z4740 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2021,(R (R Z5652 u26 26) u90 90),Z2021,Z2021⟩,⟨Z2742,(R Z6966 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3829,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1460 u90 90),(R Z4868 u8 8),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2212 43),Z5789,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2869,(R (R Z7306 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u109 Z664 109),Z4192,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1616 87),Z5050,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2325 109),Z6312,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3104 124),(R (R Z7433 u64 64) u88 88),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u87 Z969 87),Z4472,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6787,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3297 124),(R Z7658 u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3325,(R (R Z7686 u64 64) u88 88),(R u65 Z31 65)⟩,⟨Z1003,Z4552,Z1003,Z1003⟩,⟨Z1888,(R (R Z5598 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2602 113),Z6850,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3665,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1275 u26 26),(R Z4787 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2078,Z5707,Z2078,Z2078⟩,⟨Z2787,(R Z7001 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),Z3886,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1513,(R Z4903 u8 8),Z1513,Z1513⟩,⟨(R u107 Z2236 107),Z5837,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,(R Z7354 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z750,(R (R Z4262 u26 26) u90 90),Z750,Z750⟩,⟨Z1664,Z5253,Z1664,Z1664⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6448 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3180 u64 64),(R Z7507 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,Z7776,(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z4616,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1950,(R (R Z5616 u26 26) u90 90),Z1950,Z1950⟩,⟨(R u124 Z2659 124),(R Z6904 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3722,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1385,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1385,Z1385⟩,⟨Z2094,Z5731,Z2094,Z2094⟩,⟨(R u87 Z2822 87),(R Z7032 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z597,(R (R (R Z4000 u8 8) u26 26) u90 90),Z597,Z597⟩,⟨Z1572,(R (R Z4986 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u107 Z2272 107),Z5978,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3016 43),(R Z7385 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z4429 u26 26) u90 90),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1743,Z5276,Z1743,Z1743⟩,⟨Z2479,Z6588,Z2479,Z2479⟩,⟨Z3206,(R Z7576 u88 88),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3547,(R Z7802 u64 64),(R Z162 u8 8)⟩,⟨(R u22 Z1104 22),Z4704,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z1993 u70 70),(R (R Z5634 u26 26) u90 90),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2708 113),(R Z6939 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3773,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z4852 u8 8),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2175,Z5766,Z2175,Z2175⟩,⟨Z2850,Z7279,Z2850,Z2850⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4070 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1604,Z5021,Z1604,Z1604⟩,⟨(R u45 Z2312 45),(R (R Z6248 u16 16) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3091 124),Z7414,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z4451 u26 26) u90 90),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1781,(R (R Z5342 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3252,(R Z7643 u88 88),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z183,Z3615,(R Z7839 u64 64),Z183⟩,⟨(R u87 Z1189 87),(R Z4744 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,Z5658,Z2046,Z2046⟩,⟨Z2751,(R (R Z6972 u70 70) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R u78 Z496 78),Z3847,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1471,(R Z4874 u8 8),Z1471,Z1471⟩,⟨(R u43 Z2217 43),Z5795,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2877,(R (R Z7320 u16 16) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4204 u26 26) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1625,(R (R Z5195 u26 26) u90 90),Z1625,Z1625⟩,⟨Z2329,(R Z6346 u64 64),Z2329,Z2329⟩,⟨(R u45 Z3113 45),Z7449,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z982,Z4484,Z982,Z982⟩,⟨Z1853,Z5382,Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6797,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3302 124),(R (R Z7666 u64 64) u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35438 ok35438)
